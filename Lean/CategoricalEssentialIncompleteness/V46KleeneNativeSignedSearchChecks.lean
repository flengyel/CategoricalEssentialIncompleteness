/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneNativeSignedSearch
public import CategoricalEssentialIncompleteness.V46SequenceComputationLaws

/-! # Native signed search for two bounded numberings and an equational numbering -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch CategoryTheory

namespace CategoricalEssentialIncompleteness.V46.KleeneIndexedTheories.NativeSignedSearch

open NamedArithmeticSignature
open KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch

example (G : 𝚺₁.Semisentence 3) (d : ℕ) (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G)
    (e n : ℕ) :
    ((alpha G d).val.Evalb ![n] →
      SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (axioms G e)
        (instanceFormula G d n)) ∧
    ((beta G d).val.Evalb ![n] →
      SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (axioms G e)
        (.neg (instanceFormula G d n))) :=
  ⟨positive_derivation G d (axioms G e) (extends_PA G e) n,
    negative_derivation G d hf (axioms G e) (extends_PA G e) n⟩

example (G : 𝚺₁.Semisentence 3) (d : ℕ) (P : 𝚺₁.Semisentence 2) (a : ℕ)
    (ha : 𝗣𝗔 ⊢ uniformSentence (KleeneComputation.programSection G a) (searchGraph G d P)) :
    (𝗣𝗔 ⊢ soundSentence G d P a) ∧ (𝗣𝗔 ⊢ domainSentence G d P a) :=
  laws_of_realization G d P a ha

private theorem certificate_signed_search :
    ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence CertificateNumbering.graph d) ∧
      (𝗣𝗔 ⊢ soundSentence CertificateNumbering.graph d
        (translatedProvability (KleeneComputation.indexGraph
          CertificateNumbering.computation CertificateNumbering.outputGraph)) a) ∧
      (𝗣𝗔 ⊢ domainSentence CertificateNumbering.graph d
        (translatedProvability (KleeneComputation.indexGraph
          CertificateNumbering.computation CertificateNumbering.outputGraph)) a) ∧
      IndependentSentenceAssignment CertificateNumbering.graph d (CertificateParameters.specialize a) := by
  obtain ⟨d, a, hd, ha, hq⟩ := bounded_signed_search_of_recursion
    CertificateNumbering.computation CertificateNumbering.outputGraph CertificateNumbering.output_functional
    CertificateNumbering.recursion_PA (CertificateParameters.specialize (M := ℕ))
    CertificateParameters.specialize_primrec (fun a e x y =>
      (CertificateNumbering.least_graph _ x y).trans ((CertificateParameters.specialize_eval a e x y).trans
        (CertificateNumbering.least_graph a (ExponentialPairing.code e x) y).symm))
  exact ⟨d, a, hd, ha.1, ha.2, hq⟩

private theorem sequence_signed_search :
    ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence SequenceComputationNumbering.graph d) ∧
      (𝗣𝗔 ⊢ soundSentence SequenceComputationNumbering.graph d
        (translatedProvability (KleeneComputation.indexGraph
          SequenceComputationNumbering.computation SequenceComputationNumbering.outputGraph)) a) ∧
      (𝗣𝗔 ⊢ domainSentence SequenceComputationNumbering.graph d
        (translatedProvability (KleeneComputation.indexGraph
          SequenceComputationNumbering.computation SequenceComputationNumbering.outputGraph)) a) ∧
      IndependentSentenceAssignment SequenceComputationNumbering.graph d (CertificateParameters.specialize a) := by
  have hr : 𝗣𝗔 ⊢ functionalSentence SequenceComputationNumbering.outputGraph := by
    apply complete.{0} 𝗣𝗔
    intro M _ _
    rw [models_iff, functionalSentence_eval]
    intro q y z hy hz
    exact ((SequenceComputationNumbering.output_eval q y).mp hy).trans
      ((SequenceComputationNumbering.output_eval q z).mp hz).symm
  obtain ⟨d, a, hd, ha, hq⟩ := bounded_signed_search_of_recursion
    SequenceComputationNumbering.computation SequenceComputationNumbering.outputGraph hr
    SequenceComputationNumbering.recursion_PA (CertificateParameters.specialize (M := ℕ))
    CertificateParameters.specialize_primrec (fun a e x y =>
      (SequenceComputationNumbering.graph_eval _ x y).trans ((CertificateParameters.specialize_eval a e x y).trans
        (SequenceComputationNumbering.graph_eval a (ExponentialPairing.code e x) y).symm))
  exact ⟨d, a, hd, ha.1, ha.2, hq⟩

example (d a : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence KleeneEquational.Arithmetization.graph d)
    (ha : (𝗣𝗔 ⊢ soundSentence KleeneEquational.Arithmetization.graph d (translatedProvability equationalIndexGraph) a) ∧
      (𝗣𝗔 ⊢ domainSentence KleeneEquational.Arithmetization.graph d (translatedProvability equationalIndexGraph) a))
    (s : ℕ → ℕ → ℕ) (hs : Primrec₂ s)
    (section_eq : ∀ e x y : ℕ, KleeneEquational.Arithmetization.graph.val.Evalb ![s a e, x, y] ↔
      KleeneEquational.Arithmetization.graph.val.Evalb ![a, ExponentialPairing.code e x, y]) :
    ∃ q : ArithmeticIndexedAxioms.parameter ⟶ ArithmeticIndexedAxioms.sentence,
      (∀ e : ℕ, ((PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 ℕ).map q
        (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ e)).val.val = theta KleeneEquational.Arithmetization.graph d (s a e)) ∧
      ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system (axioms KleeneEquational.Arithmetization.graph e)) →
        independentAt (axioms KleeneEquational.Arithmetization.graph e)
          ((PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 ℕ).map q
            (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ e)).val.val :=
  equational_signed_search d hd a ha s hs section_eq

#print axioms theta_primrec
#print axioms instance_word
#print axioms least_computation_functional
#print axioms diagonalGraph_functional
#print axioms diagonal_exists_of_recursion
#print axioms disjoint_PA
#print axioms numeral_PA
#print axioms beta_refutes_alpha_PA
#print axioms positive_derivation
#print axioms negative_derivation
#print axioms standard_bounds
#print axioms elementary_bounds
#print axioms exact_at
#print axioms searchGraph_functional
#print axioms laws_of_realization
#print axioms search_exists_of_recursion
#print axioms section_at
#print axioms fiber_disjoint
#print axioms independent_of_row
#print axioms standard_realizer_of_enumeration
#print axioms standard_diagonal_of_enumeration
#print axioms independent_of_standard_realization
#print axioms independent_instance
#print axioms assignment
#print axioms translated_fibers
#print axioms extends_PA
#print axioms source_category_signed_search
#print axioms sentence_morphism
#print axioms translated_signed_search
#print axioms standard_enumeration
#print axioms bounded_signed_search
#print axioms bounded_signed_search_of_recursion
#print axioms bounded_standard_enumeration
#print axioms equational_signed_search
#print axioms certificate_signed_search
#print axioms sequence_signed_search

end CategoricalEssentialIncompleteness.V46.KleeneIndexedTheories.NativeSignedSearch
