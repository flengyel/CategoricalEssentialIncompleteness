/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneProgramClasses
public import CategoricalEssentialIncompleteness.V46KleenePrintedEvaluationPA
public import CategoricalEssentialIncompleteness.V46KleeneIdentityProgramPA

/-! # Identities and composition of morphisms represented by equational program indices -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment CategoryTheory
open FailureOfComposition FailureOfComposition.ProofSearch FailureOfComposition.ConcreteEvaluator
open FailureOfComposition.UniformIndexQuotient FailureOfComposition.TypedProgramCategory
open FailureOfComposition.TypedNearProduct
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.ProgramClasses
open PrimeCoordinates

private theorem compose_natCast {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (f e : ℕ) :
    ((PrintedEvaluation.compose f e : ℕ):M)=PrintedEvaluation.compose (f:M) (e:M) := by
  let j := PrintedEvaluation.compose f e
  let C := PrintedEvaluation.compositionGraph
  have hn : C.val.Evalb ![j,f,e] := (PrintedEvaluation.compositionGraph_eval _ _ _).mpr rfl
  have hm := bold_sigma_one_completeness' (M:=M) C.sigma_prop hn
  rw [numeral_eq_natCast] at hm
  have hv : Nat.cast ∘ (![j,f,e] : Fin 3 → ℕ)=![(j:M),(f:M),(e:M)] := by
    funext k
    fin_cases k <;> rfl
  exact (PrintedEvaluation.compositionGraph_eval (j:M) (f:M) (e:M)).mp (hv ▸ hm)

theorem comp_uniform (f e : ℕ) : Uniform 𝗣𝗔 (nativeGraph (PrintedEvaluation.compose f e))
    (ProofSearch.comp (nativeGraph f) (nativeGraph e)) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,uniformSentence_eval]
  intro x z
  simpa [nativeGraph,KleeneComputation.programSection,numeral_eq_natCast_app,compose_natCast] using
    PrintedEvaluation.composition_eval (f:M) (e:M) x z

theorem id_uniform : Uniform 𝗣𝗔 (nativeGraph IdentitySystem.identityIndex) ProofSearch.identity := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,uniformSentence_eval]
  intro x y
  simpa [nativeGraph,KleeneComputation.programSection,numeral_eq_natCast_app,IdentitySystem.program_value] using
    IdentitySystem.graph_iff x y

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]

theorem printed_comp (X Y Z : PrintedObjectCoding.NormalizedCategory T) (e f : ℕ) :
    arrow T X Y e ≫ arrow T Y Z f=arrow T X Z (PrintedEvaluation.compose f e) :=
  arrow_comp T e f _ (WeakerThan.pbl (comp_uniform f e))

theorem printed_id (X : PrintedObjectCoding.NormalizedCategory T) :
    arrow T X X IdentitySystem.identityIndex=𝟙 X := by
  apply (PrintedObjectCoding.homProgramEquiv T X X).injective
  change classOf T (toHistory IdentitySystem.identityIndex)=objectIdempotent T .omega
  rw [objectIdempotent_omega,one_eq_classOf]
  apply (classOf_eq_classOf_iff T _ _).mpr
  exact uniform_trans (uniform_symm (forward_uniform T _))
    (uniform_trans (WeakerThan.pbl id_uniform) (uniform_symm (WeakerThan.pbl eventualGraph_identity)))

end CategoricalEssentialIncompleteness.V46.KleeneEquational.ProgramClasses
