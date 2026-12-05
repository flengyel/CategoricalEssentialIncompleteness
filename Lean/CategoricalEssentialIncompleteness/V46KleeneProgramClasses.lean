/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneHistoryCheckerSoundness
public import CategoricalEssentialIncompleteness.V46KleeneTranslatedEvaluationPA
public import CategoricalEssentialIncompleteness.V46PrintedObjectCodingModels

/-! # The quotient of equational program indices in the syntactic category

For an extension `T` of PA, two indices are equivalent if `T` proves that
their graphs agree on all inputs and outputs. The translations between
equational programs and computation histories induce inverse maps on the quotients.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment CategoryTheory
open FailureOfComposition FailureOfComposition.ProofSearch FailureOfComposition.ConcreteEvaluator
open FailureOfComposition.UniformIndexQuotient
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.ProgramClasses
open PrimeCoordinates KleeneComputation

abbrev nativeGraph (e : ℕ) := programSection computationGraph e
abbrev toHistory (e : ℕ) : ℕ := historyIndex computationGraph e

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem history_standard (e : ℕ) (x y : M) :
    UniformTrace.graph.val.Evalb ![(e:M),x,y] ↔ (eventualGraph e).val.Evalb ![x,y] := by
  simpa [numeral_eq_natCast_app] using canonicalPartrecGraphFormula_eval_iff_eventualGraph e x y

theorem native_history (e : ℕ) (x y : M) :
    (nativeGraph e).val.Evalb ![x,y] ↔ (eventualGraph (toHistory e)).val.Evalb ![x,y] := by
  have hF := ReverseTranslation.numeral_pair (M:=M) (historyIndexGraph computationGraph)
    ((historyIndexGraph_eval computationGraph (toHistory e) e).mpr rfl)
  have hf := (historyIndexGraph_eval computationGraph (toHistory e:M) (e:M)).mp hF
  have h := (ReverseTranslation.forward_at (e:M) x y).symm
  rw [← hf] at h
  simpa [nativeGraph,programSection,numeral_eq_natCast_app] using h.trans (history_standard (toHistory e) x y)

theorem native_reverse (i : ℕ) (x y : M) :
    (nativeGraph (HistoryChecker.translate i)).val.Evalb ![x,y] ↔ (eventualGraph i).val.Evalb ![x,y] := by
  have hr := ReverseTranslation.numeral_pair (M:=M) _ (HistoryChecker.translation_numeral i)
  have h := (ReverseTranslation.reverse_at (M:=M) _ HistoryChecker.reverse_translation_PA).2
    (i:M) (HistoryChecker.translate i:M) x y hr
  simpa [nativeGraph,programSection,numeral_eq_natCast_app] using h.trans (history_standard i x y)

end Models

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]

theorem forward_uniform (e : ℕ) : Uniform T (nativeGraph e) (eventualGraph (toHistory e)) := by
  apply WeakerThan.pbl (𝓢 := 𝗣𝗔)
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,uniformSentence_eval]
  exact native_history e

theorem reverse_uniform (i : ℕ) : Uniform T (nativeGraph (HistoryChecker.translate i)) (eventualGraph i) := by
  apply WeakerThan.pbl (𝓢 := 𝗣𝗔)
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,uniformSentence_eval]
  exact native_reverse i

def graphSetoid : Setoid ℕ where
  r e f := Uniform T (nativeGraph e) (nativeGraph f)
  iseqv := ⟨fun _ => uniform_refl T _,fun h => uniform_symm h,fun h k => uniform_trans h k⟩

abbrev NativeQuotient := Quotient (graphSetoid T)

def nativeClass (e : ℕ) : NativeQuotient T := Quotient.mk _ e

theorem nativeClass_eq (e f : ℕ) :
    nativeClass T e=nativeClass T f ↔ Uniform T (nativeGraph e) (nativeGraph f) :=
  ⟨Quotient.exact,fun h => @Quotient.sound ℕ (graphSetoid T) e f h⟩

def programEquiv : NativeQuotient T ≃ ProgramQuotient T where
  toFun := Quotient.lift (fun e => classOf T (toHistory e)) (by
    intro a b h
    apply (classOf_eq_classOf_iff T _ _).mpr
    exact uniform_trans (uniform_symm (forward_uniform T a)) (uniform_trans h (forward_uniform T b)))
  invFun := Quotient.lift (fun i => nativeClass T (HistoryChecker.translate i)) (by
    intro i j h
    apply (nativeClass_eq T _ _).mpr
    exact uniform_trans (reverse_uniform T i) (uniform_trans h (uniform_symm (reverse_uniform T j))))
  left_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | _ e =>
      apply (nativeClass_eq T _ _).mpr
      exact uniform_trans (reverse_uniform T (toHistory e)) (uniform_symm (forward_uniform T e))
  right_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | _ i =>
      apply (classOf_eq_classOf_iff T _ _).mpr
      exact uniform_trans (uniform_symm (forward_uniform T (HistoryChecker.translate i))) (reverse_uniform T i)

@[simp] theorem programEquiv_nativeClass (e : ℕ) :
    programEquiv T (nativeClass T e)=classOf T (toHistory e) := rfl

/-- For objects `X` and `Y`, morphisms from `X` to `Y` correspond bijectively to classes of equational program indices. -/
def homEquiv (X Y : PrintedObjectCoding.NormalizedCategory T) : (X ⟶ Y) ≃ NativeQuotient T :=
  (PrintedObjectCoding.homProgramEquiv T X Y).trans (programEquiv T).symm

def arrow (X Y : PrintedObjectCoding.NormalizedCategory T) (e : ℕ) : X ⟶ Y :=
  (homEquiv T X Y).symm (nativeClass T e)

theorem arrow_eq (X Y : PrintedObjectCoding.NormalizedCategory T) (e f : ℕ) :
    arrow T X Y e=arrow T X Y f ↔ Uniform T (nativeGraph e) (nativeGraph f) :=
  (homEquiv T X Y).symm.injective.eq_iff.trans (nativeClass_eq T e f)

theorem arrow_relation (X Y : PrintedObjectCoding.NormalizedCategory T) (e : ℕ)
    (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] (x y : M) :
    SyntacticModel.programRelation T M (arrow T X Y e).hom.val x y ↔ (nativeGraph e).val.Evalb ![x,y] := by
  change (eventualGraph (toHistory e)).val.Evalb ![x,y] ↔ _
  have h := consequence_iff.mp (Theory.Proof.sound (forward_uniform T e)) M inferInstance
  rw [models_iff,uniformSentence_eval] at h
  exact (h x y).symm

/-- If `T` proves that the graph of `j` is the relational composite of the graphs of `e` followed by `f`, then `j` represents their composite morphism. -/
theorem arrow_comp {X Y Z : PrintedObjectCoding.NormalizedCategory T} (e f j : ℕ)
    (h : Uniform T (nativeGraph j) (ProofSearch.comp (nativeGraph f) (nativeGraph e))) :
    arrow T X Y e ≫ arrow T Y Z f=arrow T X Z j := by
  apply (PrintedObjectCoding.homProgramEquiv T X Z).injective
  change classOf T (compIndex (toHistory f) (toHistory e))=classOf T (toHistory j)
  apply (classOf_eq_classOf_iff T _ _).mpr
  exact uniform_trans (WeakerThan.pbl (eventualGraph_composition _ _))
    (uniform_trans (uniform_comp_congr (uniform_symm (forward_uniform T f)) (uniform_symm (forward_uniform T e)))
      (uniform_trans (uniform_symm h) (forward_uniform T j)))

end CategoricalEssentialIncompleteness.V46.KleeneEquational.ProgramClasses
