/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneIndexedConclusionImagePA

/-! # The signed search for the image of the indexed conclusion

One equational program searches the positive and negative instances of the
concrete conclusion image. The two-step parameter function of Lemma 6.1
specializes this program to each ordinary theory index.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.IndexedConclusion
open KleeneComputation DiagonalProofBounds SignedSearch KleeneIndexedTheories.NativeSignedSearch
open EquationalParameters
local notation "G" => computationGraph
local notation "I" => historyIndexGraph G
local notation "Pr" => IndexedConclusion.provability

def diagonalIndex : ℕ := program (diagonalGraph G)
def signedIndex : ℕ := program (searchGraph G diagonalIndex Pr)

theorem functional_PA : 𝗣𝗔 ⊢ functionalFamilySentence G := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,functionalFamilySentence] using
    (fun (e x y z : M) (hy : (G).val.Evalb ![e,x,y]) (hz : (G).val.Evalb ![e,x,z]) => computation_functional hy hz)

theorem diagonal_PA : 𝗣𝗔 ⊢ diagonalSentence G diagonalIndex := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h := program_eval (M:=M) (diagonalGraph G) (diagonalGraph_functional G functional_PA)
  simpa [models_iff,diagonalSentence,diagonalGraph,diagonalIndex,numeral_eq_natCast_app] using h

theorem signed_laws : searchLaws G diagonalIndex Pr signedIndex :=
  laws_of_realization G diagonalIndex Pr signedIndex (ReverseTranslation.realizes
    HistoryChecker.translationGraph HistoryChecker.reverse_translation_PA HistoryChecker.translate HistoryChecker.translation_numeral
    (searchGraph G diagonalIndex Pr) (searchGraph_functional G diagonalIndex Pr))

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem axiom_comparison (e z : M) :
    (KleeneIndexedTheories.axiomGraph ArithmeticIndexedPAEnumeration.axiomCodes G).val.Evalb ![e,z] ↔
    (ArithmeticIndexedAxioms.axiomGraph ArithmeticIndexedPAEnumeration.axiomCodes).val.Evalb ![historyIndex G e,z] := by
  rw [KleeneIndexedTheories.axiomGraph_eval,ArithmeticIndexedAxioms.axiomGraph_eval]
  exact and_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun y => (forward_at e z y).symm))

theorem signs_agree (d : ℕ) (e x : M) :
    ((positive G d Pr).val.Evalb ![e,x] ↔ (positive G d (translatedProvability I)).val.Evalb ![e,x]) ∧
    ((negative G d Pr).val.Evalb ![e,x] ↔ (negative G d (translatedProvability I)).val.Evalb ![e,x]) := by
  simp only [positive,negative,ArithmeticUniformSearch.positive_eval,ArithmeticUniformSearch.negative_eval]
  exact ⟨provability_comparison _ _,provability_comparison _ _⟩

theorem signed_relation_agrees (d : ℕ) (e x z : M) :
    (signedRelation G d Pr).val.Evalb ![e,x,z] ↔ (signedRelation G d (translatedProvability I)).val.Evalb ![e,x,z] := by
  have h := signs_agree d e x
  simp only [signedRelation,ArithmeticUniformSearch.reversedRelation_eval]
  exact or_congr (and_congr h.1 Iff.rfl) (and_congr h.2 Iff.rfl)

end Models

/-- The same index has both PA search laws for the translated proof predicate. -/
theorem translated_laws : searchLaws G diagonalIndex (translatedProvability I) signedIndex := by
  constructor
  · apply complete.{0} 𝗣𝗔
    intro M _ _
    have h (e x w z : M) (hw : w=ExponentialPairing.code e x) (hz : (G).val.Evalb ![(signedIndex:M),w,z]) :
        (signedRelation G diagonalIndex (translatedProvability I)).val.Evalb ![e,x,z] := by
      subst w
      exact (signed_relation_agrees _ _ _ _).mp (sound_at G diagonalIndex Pr signedIndex signed_laws e x z hz)
    simpa [models_iff,soundSentence,numeral_eq_natCast_app] using h
  · apply complete.{0} 𝗣𝗔
    intro M _ _
    have h (e x w : M) (hw : w=ExponentialPairing.code e x) :
        (∃ z : M, (G).val.Evalb ![(signedIndex:M),w,z]) ↔
        (positive G diagonalIndex (translatedProvability I)).val.Evalb ![e,x] ∨
          (negative G diagonalIndex (translatedProvability I)).val.Evalb ![e,x] := by
      subst w
      have hh := signs_agree diagonalIndex e x
      exact (SignedSearch.domain_at G diagonalIndex Pr signedIndex signed_laws e x).trans (or_congr hh.1 hh.2)
    simpa [models_iff,domainSentence,numeral_eq_natCast_app] using h

theorem proof_fibers : proofFibers Pr (fun e => ArithmeticUniformIndependent.gamma (historyIndex G e)) := by
  intro e z
  exact (provability_comparison e z).trans (translated_fibers I (historyIndex G) (historyIndexGraph_eval G) e z)

/-- The numerical parameter in the independent sentence is obtained by
applying the native parameter twice, as in the proof of Lemma 6.1. -/
theorem signed_assignment : IndependentSentenceAssignment G diagonalIndex (specialize (M:=ℕ) signedIndex) := by
  apply sentence_morphism G diagonalIndex _ (specialize_primrec.comp (Primrec.const signedIndex) Primrec.id)
  intro e hc
  have hax := KleeneIndexedTheories.axioms_agree (e:=e) (j:=historyIndex G e)
    (fun z => exists_congr fun y => (forward_at e z y).symm)
  have hproof := independent_instance G diagonalIndex Pr functional_PA diagonal_PA signedIndex signed_laws
    (fun t => ArithmeticUniformIndependent.gamma (historyIndex G t)) proof_fibers e (specialize signedIndex e)
    (ArithmeticIndexedPAEnumeration.fiber_extendsPA (historyIndex G e)) ((KleeneIndexedTheories.consistent_iff hax).mp hc)
    (fun x y => specialize_eval signedIndex e x y)
  exact ⟨fun hp => hproof.1 ((KleeneIndexedTheories.derives_iff hax _).mp hp),
    fun hn => hproof.2 ((KleeneIndexedTheories.derives_iff hax _).mp hn)⟩

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.IndexedConclusion
