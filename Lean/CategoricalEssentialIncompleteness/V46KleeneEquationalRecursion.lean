/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneChosenTraceSentences
public import CategoricalEssentialIncompleteness.V46CertificateRecursion

/-! # The recursion theorem for the chosen equational trace formula

Montagna applies Feferman's Theorem 2.13 on p. 109 to realize a functional
existential formula. For a family with a program parameter, translate that
parameter inside the family before taking a fixed point. The resulting
equation uses the same standard equational index on both sides.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.ChosenTrace
open KleeneComputation

private def translatedFamily (R : 𝚺₁.Semisentence 2) (A : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 3 :=
  .mkSigma “i x y. ∃ j, !R.val j i ∧ !A.val j x y”

private theorem translatedFamily_eval (A : 𝚺₁.Semisentence 3)
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (i x y : M) :
    (translatedFamily HistoryChecker.translationGraph A).val.Evalb ![i,x,y] ↔
      A.val.Evalb ![EquationalParameters.reverseIndex i,x,y] := by
  simp [translatedFamily,EquationalParameters.translationGraph_eval]

/-- The same index occurs in the chosen evaluation graph and in the given
family, uniformly at all arguments in PA. -/
theorem recursion_PA (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B)
    (A : 𝚺₁.Semisentence 3) (ha : 𝗣𝗔 ⊢ functionalFamilySentence A) :
    ∃ j : ℕ, 𝗣𝗔 ⊢ recursionSentence B A j := by
  let family := translatedFamily HistoryChecker.translationGraph A
  have hf : 𝗣𝗔 ⊢ functionalFamilySentence family := by
    apply complete.{0} 𝗣𝗔
    intro M _ _
    have h := consequence_iff.mp (Theory.Proof.sound ha) M inferInstance
    have hh : ∀ j x y z : M, A.val.Evalb ![j,x,y] → A.val.Evalb ![j,x,z] → y=z := by
      simpa [models_iff,functionalFamilySentence] using h
    have he (i x y z : M) := hh (EquationalParameters.reverseIndex i) x y z
    simpa [models_iff,functionalFamilySentence,family,translatedFamily_eval] using he
  obtain ⟨i,hi⟩ := CertificateNumbering.recursion_PA family hf
  let j := HistoryChecker.translate i
  refine ⟨j,?_⟩
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have hj : (j:M)=EquationalParameters.reverseIndex (i:M) :=
    (EquationalParameters.translationGraph_eval _ _).mp
      (ReverseTranslation.numeral_pair _ (HistoryChecker.translation_numeral i))
  have h := consequence_iff.mp (Theory.Proof.sound hi) M inferInstance
  have hiM : ∀ x y : M, CertificateNumbering.graph.val.Evalb ![(i:M),x,y] ↔
      family.val.Evalb ![(i:M),x,y] := by
    simpa [models_iff,recursionSentence,numeral_eq_natCast_app] using h
  have he (x y : M) : B.val.Evalb ![(j:M),x,y] ↔ A.val.Evalb ![(j:M),x,y] := by
    rw [hj]
    exact (agreement_at B hb _ x y).trans ((EquationalParameters.reverse_at (i:M) x y).trans
      ((CertificateNumbering.least_graph (i:M) x y).symm.trans ((hiM x y).trans (translatedFamily_eval A _ x y))))
  simpa [models_iff,recursionSentence,numeral_eq_natCast_app] using he

/-- The partial identity on a unary existential predicate has a standard
program with the PA equation used in Section 6.1. -/
theorem predicate_section (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B) (C : SyntacticPredicates.Carrier) :
    𝗣𝗔 ⊢ uniformSentence
      (programSection B (EquationalParameters.program (SyntacticPredicates.GraphMorphism.identityGraph C)))
      (SyntacticPredicates.GraphMorphism.identityGraph C) :=
  realization B hb _ (SyntacticPredicates.GraphMorphism.identity 𝗣𝗔 C).functional

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.ChosenTrace
