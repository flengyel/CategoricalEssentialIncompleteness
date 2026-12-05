/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxWordCarriers
public import CategoricalEssentialIncompleteness.V46ExponentialListAlgebra

/-! # The syntax-word comparison in every model of the theory -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition.CodedObjectMembership
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding Constructor

variable (d : ℕ) {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

@[simp] theorem from_append (u w : M) :
    fromPolynomialWord d (Words.append u w) =
      ExponentialLists.append (fromPolynomialWord d u) (fromPolynomialWord d w) := by
  simp [fromPolynomialWord,ExponentialLists.append]

@[simp] theorem to_append (u w : M) :
    toPolynomialWord d (ExponentialLists.append u w) =
      Words.append (toPolynomialWord d u) (toPolynomialWord d w) := by
  simp [toPolynomialWord,ExponentialLists.append]

@[simp] theorem from_snoc (w : M) (c : Constructor d) (l : M) :
    fromPolynomialWord d (concat w (c.polynomialRecord l)) =
      ExponentialLists.append (fromPolynomialWord d w) (ExponentialLists.cons (c.record l) 0) := by
  simp [fromPolynomialWord,ExponentialLists.append,fromNative_eval _ _ _ (mem_all c)]

@[simp] theorem to_snoc (w : M) (c : Constructor d) (l : M) :
    toPolynomialWord d (ExponentialLists.append w (ExponentialLists.cons (c.record l) 0)) =
      concat (toPolynomialWord d w) (c.polynomialRecord l) := by
  simp [toPolynomialWord,ExponentialLists.append,toNative_eval _ _ _ (mem_all c)]

variable (V : Carrier) (σ π : ℕ → Carrier) (sort : Bool)

abbrev nativeCarrier := Postfix.carrier sort (termShape V σ d) (formulaShape V π d)

/-- A printed sequence is accepted exactly when it satisfies the coefficient predicates
and its constructor records leave a singleton stack of the requested sort. -/
def printedCarrier : Carrier := let C := printedCoefficients V σ π d; let E := toWordGraph d
  let P := Postfix.plainCarrier sort (termShape V σ d) (formulaShape V π d)
  .mkSigma “z. !C.val z ∧ ∃ w, !E.val w z ∧ !P.val w”

theorem printedCarrier_eval (z : M) : (printedCarrier d V σ π sort).val.Evalb ![z] ↔
    (printedCoefficients V σ π d).val.Evalb ![z] ∧
      (nativeCarrier d V σ π sort).val.Evalb ![toPolynomialWord d z] := by
  rw [nativeCarrier,Postfix.carrier_plain_model]
  simp [printedCarrier]

theorem native_to_printed (w : M) (hw : (nativeCarrier d V σ π sort).val.Evalb ![w]) :
    (printedCarrier d V σ π sort).val.Evalb ![fromPolynomialWord d w] := by
  have hc := ((Postfix.carrier_eval sort _ _ w).mp hw).1
  apply (printedCarrier_eval d V σ π sort _).mpr
  exact ⟨fromWord_coefficients V σ π d w hc,by rw [to_from V σ π d w hc]; exact hw⟩

def encodingGraph : 𝚺₁.Semisentence 2 := let N := nativeCarrier d V σ π sort; let E := fromWordGraph d
  .mkSigma “w z. !N.val w ∧ !E.val z w”

@[simp] theorem encodingGraph_eval (w z : M) :
    (encodingGraph d V σ π sort).val.Evalb ![w,z] ↔
      (nativeCarrier d V σ π sort).val.Evalb ![w] ∧ z = fromPolynomialWord d w := by
  simp [encodingGraph]

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]
def wordMorphism : GraphMorphism T (nativeCarrier d V σ π sort) (printedCarrier d V σ π sort) where
  graph := encodingGraph d V σ π sort
  support := by
    apply complete.{0} T
    intro M _ hM
    let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
    rw [models_iff,supportSentence_eval]
    intro w z h
    obtain ⟨hw,rfl⟩ := (encodingGraph_eval d V σ π sort w z).mp h
    exact ⟨hw,native_to_printed d V σ π sort w hw⟩
  total := by
    apply complete.{0} T
    intro M _ hM
    let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
    rw [models_iff,totalSentence_eval]
    exact fun w hw => ⟨_,(encodingGraph_eval d V σ π sort w _).mpr ⟨hw,rfl⟩,
      fun z hz => ((encodingGraph_eval d V σ π sort w z).mp hz).2⟩

theorem wordMorphism_value (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (w : SyntacticLists.Obj T M (nativeCarrier d V σ π sort)) :
    ((SyntacticLists.F T M).map (representedArrow T (wordMorphism d V σ π sort T)) w).val =
      fromPolynomialWord d w.val := by
  have h := (PredicateInterpretation.map_class_eq_iff T M (wordMorphism d V σ π sort T) w _).mp rfl
  exact ((encodingGraph_eval d V σ π sort w.val _).mp h).2

def wordIso : Iso (C := PredicateCategory T) (nativeCarrier d V σ π sort) (printedCarrier d V σ π sort) := by
  apply PredicateInterpretation.isoOfModelsBijective T (wordMorphism d V σ π sort T)
  intro M _ hM
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
  constructor
  · intro w v he
    apply Subtype.ext
    have ew := wordMorphism_value d V σ π sort T M w
    have ev := wordMorphism_value d V σ π sort T M v
    have eq := congrArg (toPolynomialWord d) (ew.symm.trans ((congrArg Subtype.val he).trans ev))
    simpa only [to_from V σ π d _ ((Postfix.carrier_eval sort _ _ _).mp w.property).1,
      to_from V σ π d _ ((Postfix.carrier_eval sort _ _ _).mp v.property).1] using eq
  · intro z
    obtain ⟨hz,hw⟩ := (printedCarrier_eval d V σ π sort z.val).mp z.property
    exact ⟨⟨_,hw⟩,Subtype.ext ((wordMorphism_value d V σ π sort T M _).trans
      (from_to V σ π d z.val hz))⟩

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
