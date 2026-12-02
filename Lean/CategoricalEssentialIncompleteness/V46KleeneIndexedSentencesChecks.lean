/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneSentenceGraphPA
public import CategoricalEssentialIncompleteness.V46KleeneSuccessfulReaders
public import CategoricalEssentialIncompleteness.V46KleeneFixedSectionTotality

/-! # Index translation, standard derivations and arithmetic sentence values -/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneIndexedTheories
open NamedArithmeticSignature

variable (K : 𝚺₀.Semisentence 3) (U : Graph)

example (hU : 𝗣𝗔 ⊢ functionalSentence U) (A : SyntacticPredicates.Carrier) :
    𝗣𝗔 ⊢ boundedFiberSentence K U A := bounded_fibers_PA K U hU A

example : 𝗣𝗔 ⊢ sentenceTotal K U := sentenceTotal_PA K U

example (e z : ℕ) : (sentenceGraph K U).val.Evalb ![e, z] ↔
    z = sentenceNumber (KleeneComputation.historyIndex K U e) := sentenceGraph_standard K U e z

example (hU : 𝗣𝗔 ⊢ functionalSentence U) :
    ∃ q : ArithmeticIndexedAxioms.parameter ⟶ ArithmeticIndexedAxioms.sentence,
      ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system
          (axioms (KleeneComputation.graph K U) e)) →
        ∃ φ : Formula, φ.freeVariables = [] ∧
          formulaCode φ = ((PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 ℕ).map q
            (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ e)).val.val ∧
          ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound
            (axioms (KleeneComputation.graph K U) e) φ ∧
          ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound
            (axioms (KleeneComputation.graph K U) e) (.neg φ) := by
  obtain ⟨q, _, hq⟩ := bounded_sentences K U hU
  exact ⟨q, hq⟩

example (i : ℕ) : 𝗣𝗔 ⊬ NumberingRepresentationObstruction.sectionTotal
    (KleeneComputation.graph (NumberingRepresentationObstruction.restrictedTest K) U) i :=
  NumberingRepresentationObstruction.no_fixed_total_section K U i

example : ∃ R : 𝚺₀.Semisentence 3,
    (∀ e x q : ℕ, R.val.Evalb ![e, x, q] ↔ K.val.Evalb ![e, x, q]) ∧
    (∀ e x q y : ℕ, (KleeneComputation.trace R U).val.Evalb ![e,x,q,y] ↔
      (KleeneComputation.trace K U).val.Evalb ![e,x,q,y]) ∧
    (∀ e x y : ℕ, (KleeneComputation.graph R U).val.Evalb ![e,x,y] ↔
      (KleeneComputation.graph K U).val.Evalb ![e,x,y]) ∧
    ∀ i : ℕ, 𝗣𝗔 ⊬ NumberingRepresentationObstruction.sectionTotal (KleeneComputation.graph R U) i :=
  ⟨NumberingRepresentationObstruction.restrictedTest K,
    NumberingRepresentationObstruction.standard_test K,
    NumberingRepresentationObstruction.standard_trace K U,
    NumberingRepresentationObstruction.standard_graph K U,
    NumberingRepresentationObstruction.no_fixed_total_section K U⟩

example (V : Graph) (h : 𝗣𝗔 ⊢ KleeneComputation.readerAgreement K U V) :
    𝗣𝗔 ⊢ KleeneComputation.readerTraceAgreement K U V :=
  KleeneComputation.reader_agreement_PA K U V h

example (L : 𝚺₀.Semisentence 3) (V : Graph) (ht : 𝗣𝗔 ⊢ KleeneComputation.testAgreement K L)
    (hr : 𝗣𝗔 ⊢ KleeneComputation.readerAgreement K U V) :
    𝗣𝗔 ⊢ KleeneComputation.computationAgreement K U V L :=
  KleeneComputation.equivalent_computations_PA K U V L ht hr

#print axioms axioms_agree
#print axioms extends_PA
#print axioms fiber_model
#print axioms derives_iff
#print axioms consistent_iff
#print axioms bounded_fibers_PA
#print axioms parameter_morphism
#print axioms translated_sentences
#print axioms equational_sentences
#print axioms bounded_sentences
#print axioms sentenceTotal_PA
#print axioms source_program_of_fixed_point
#print axioms source_sentence_values
#print axioms source_independence
#print axioms NumberingRepresentationObstruction.restricted_binumerates
#print axioms NumberingRepresentationObstruction.exists_binumeration_without_total_section
#print axioms NumberingRepresentationObstruction.no_fixed_total_section
#print axioms KleeneComputation.reader_agreement_PA
#print axioms KleeneComputation.equivalent_computations_PA

end CategoricalEssentialIncompleteness.V46.KleeneIndexedTheories
