/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneIndexedSentences
public import CategoricalEssentialIncompleteness.V46KleeneNumberingComparison

/-! # A sentence-valued arithmetic graph for the original theory indices

For a bounded computation predicate, the forward index translation and the fixed substitution
give a single total graph. Montagna's application of Feferman's fixed point theorem realizes
a functional graph by a program in the chosen numbering.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneIndexedTheories

variable (K : 𝚺₀.Semisentence 3) (U : Graph)

/-- The input coordinate precedes the output coordinate, as in the program graph. -/
def sentenceGraph : Graph :=
  let I := KleeneComputation.indexGraph K U
  let S := CertificateParameters.specializationGraph
  let W := NamedArithmeticFixedSubstitution.graph CertificateIndependentSentences.namedAlpha
  let a := CertificateIndependentSentences.searchIndex
  .mkSigma “e z. ∃ i n, !I.val i e ∧ !S.val n !!(a) i ∧ !W.val z n”

@[simp] theorem sentenceGraph_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e z : M) :
    (sentenceGraph K U).val.Evalb ![e,z] ↔ z =
      NamedArithmeticFixedSubstitution.value CertificateIndependentSentences.namedAlpha
        (CertificateParameters.specialize (CertificateIndependentSentences.searchIndex : M)
          (KleeneComputation.historyIndex K U e)) := by
  simp [sentenceGraph, numeral_eq_natCast_app]

theorem sentenceGraph_functional : 𝗣𝗔 ⊢ functionalSentence (sentenceGraph K U) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff, functionalSentence_eval]
  intro x y z hy hz
  exact ((sentenceGraph_eval K U x y).mp hy).trans ((sentenceGraph_eval K U x z).mp hz).symm

def sentenceValues (B : Graph) : ArithmeticSentence :=
  let S := ArithmeticIndexedAxioms.sentencePredicate
  “(∀ e, ∃! z, !B.val e z) ∧ ∀ e z, !B.val e z → !S.val z”

abbrev sentenceTotal : ArithmeticSentence := sentenceValues (sentenceGraph K U)

theorem sentenceTotal_PA : 𝗣𝗔 ⊢ sentenceTotal K U := by
  apply complete.{0} 𝗣𝗔
  intro M _ hM
  have total (e : M) : ∃! z : M, (sentenceGraph K U).val.Evalb ![e,z] :=
    ⟨_, (sentenceGraph_eval K U e _).mpr rfl, fun z hz => (sentenceGraph_eval K U e z).mp hz⟩
  have closed (e z : M) (h : (sentenceGraph K U).val.Evalb ![e,z]) :
      ArithmeticIndexedAxioms.sentencePredicate.val.Evalb ![z] := by
    rw [(sentenceGraph_eval K U e z).mp h]
    exact NamedArithmeticFixedSubstitution.value_sentence CertificateIndependentSentences.namedAlpha
      CertificateIndependentSentences.namedAlpha_freeVariables _
  simpa [models_iff, sentenceTotal, sentenceValues] using And.intro total closed

/-- The fixed-point representation used on Montagna's p. 109 is needed only at the
one functional arithmetic graph that calculates the proposed sentence assignment. -/
theorem source_program_of_fixed_point
    (fixed : ∀ B : 𝚺₁.Semisentence 3, 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence B →
      ∃ i : ℕ, 𝗣𝗔 ⊢ KleeneComputation.recursionSentence (KleeneComputation.graph K U) B i) :
    ∃ i : ℕ, 𝗣𝗔 ⊢ FailureOfComposition.ProofSearch.uniformSentence
      (KleeneComputation.programSection (KleeneComputation.graph K U) i) (sentenceGraph K U) :=
  KleeneComputation.realization_of_recursion (KleeneComputation.graph K U) fixed _
    (sentenceGraph_functional K U)

theorem sentenceGraph_standard (e z : ℕ) :
    (sentenceGraph K U).val.Evalb ![e, z] ↔
      z = sentenceNumber (KleeneComputation.historyIndex K U e) := by
  simpa only [sentenceNumber, natCast_nat] using (sentenceGraph_eval K U e z)

private theorem realization_eval {M : Type} [ORingStructure M] [hM : M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (i : ℕ) (hi : 𝗣𝗔 ⊢ uniformSentence
      (KleeneComputation.programSection (KleeneComputation.graph K U) i) (sentenceGraph K U))
    (e z : M) : (KleeneComputation.programSection (KleeneComputation.graph K U) i).val.Evalb
      ![e, z] ↔ (sentenceGraph K U).val.Evalb ![e, z] := by
  have h := consequence_iff.mp (Theory.Proof.sound hi) M hM
  rw [models_iff, uniformSentence_eval] at h
  exact h e z

theorem source_sentence_values (i : ℕ) (hi : 𝗣𝗔 ⊢ uniformSentence
    (KleeneComputation.programSection (KleeneComputation.graph K U) i) (sentenceGraph K U)) :
    𝗣𝗔 ⊢ sentenceValues (KleeneComputation.programSection (KleeneComputation.graph K U) i) := by
  apply complete.{0} 𝗣𝗔
  intro M _ hM
  have h := consequence_iff.mp (Theory.Proof.sound (sentenceTotal_PA K U)) M hM
  simpa [models_iff, sentenceTotal, sentenceValues, realization_eval K U i hi] using h

theorem source_independence (hU : 𝗣𝗔 ⊢ functionalSentence U) (i : ℕ)
    (hi : 𝗣𝗔 ⊢ uniformSentence
      (KleeneComputation.programSection (KleeneComputation.graph K U) i) (sentenceGraph K U))
    (e : ℕ) (hc : Entailment.Consistent
      (ArithmeticNamedProofConnectives.system (axioms (KleeneComputation.graph K U) e))) :
    ∃ z : ℕ, (KleeneComputation.graph K U).val.Evalb ![i, e, z] ∧
      independentAt (axioms (KleeneComputation.graph K U) e) z := by
  obtain ⟨q, value, independent⟩ := bounded_sentences K U hU
  let z := sentenceNumber (KleeneComputation.historyIndex K U e)
  have hv := (realization_eval K U i hi e z).mpr ((sentenceGraph_standard K U e z).mpr rfl)
  refine ⟨z, ?_, ?_⟩
  · simpa [KleeneComputation.programSection, numeral_eq_natCast_app, natCast_nat] using hv
  · simpa only [z, ← value e] using independent e hc

end CategoricalEssentialIncompleteness.V46.KleeneIndexedTheories
