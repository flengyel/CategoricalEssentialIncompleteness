/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneSectionSentences
public import CategoricalEssentialIncompleteness.V46KleenePointwiseComposition

/-! # Evaluation and independent sentences for the two trace formulas -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment CategoryTheory
open FailureOfComposition FailureOfComposition.ProofSearch
open CategoricalRiceShapiro.PartialRecursive
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.ChosenTrace
open KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch
open KleeneIndexedTheories.NativeSignedSearch PrintedSentenceMorphism

example : 𝗣𝗔 ⊢ agreement ordinary := ordinary_PA
example : 𝗣𝗔 ⊢ agreement bounded := bounded_PA

example (A : 𝚺₁.Semisentence 3) (hA : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence A) :
    ∃ j : ℕ, 𝗣𝗔 ⊢ KleeneComputation.recursionSentence bounded A j :=
  recursion_PA bounded bounded_PA A hA

example (C : SyntacticPredicates.Carrier) :
    𝗣𝗔 ⊢ uniformSentence (KleeneComputation.programSection ordinary
        (EquationalParameters.program (SyntacticPredicates.GraphMorphism.identityGraph C)))
      (SyntacticPredicates.GraphMorphism.identityGraph C) := predicate_section ordinary ordinary_PA C

example (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] [Consistent T] (hT : REPred (AxiomCodes T)) :
    ∃ f i g : ℕ, Pointwise T (KleeneComputation.programSection bounded f)
        (KleeneComputation.programSection bounded i) ∧
      ¬Pointwise T (KleeneComputation.programSection bounded (PrintedEvaluation.compose f g))
        (KleeneComputation.programSection bounded (PrintedEvaluation.compose i g)) :=
  pointwise_noncongruence bounded bounded_PA T hT

example : 𝗣𝗔 ⊢ TranslatedEvaluation.evaluationLaws ExponentialPairing.graph ordinary
    EquationalParameters.specializationGraph PrintedEvaluation.compositionGraph PrintedEvaluation.universalIndex :=
  evaluation_PA ordinary ordinary_PA

example (e : ℕ) : 𝗣𝗔 ⊢ TranslatedEvaluation.fixedSectionLaws bounded EquationalParameters.specializationGraph
    (PrintedEvaluation.sectionIndex e) e := fixed_section_PA bounded bounded_PA e

example : ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence ordinary d) ∧ searchLaws ordinary d (provability ordinary) a ∧
    IndependentSentenceAssignment ordinary d (EquationalParameters.specialize (M:=ℕ) a) :=
  independent_assignment ordinary ordinary_PA

example : ∃ (d a : ℕ) (q : parameter ⟶ sentence), (𝗣𝗔 ⊢ diagonalSentence bounded d) ∧
    searchLaws bounded d (provability bounded) a ∧
    (∀ e : ℕ, word (interpretation.map q (point e))=theta bounded d (EquationalParameters.specialize a e)) ∧
    ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system (KleeneIndexedTheories.axioms bounded e)) →
      KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms bounded e) (word (interpretation.map q (point e))) :=
  split_assignment bounded bounded_PA

example : RecursionCategory.IsTuringMorphism SectionMorphism.evaluator := SectionMorphism.evaluator_isTuring

example (a e : ℕ) (d : ℕ) :
    word (interpretation.map (SectionMorphism.sentenceMorphism ordinary d a) (point e))=
      theta ordinary d (EquationalParameters.specialize a e) := SectionMorphism.sentence_value ordinary d a e

#print axioms ordinary_PA
#print axioms bounded_PA
#print axioms evaluation_PA
#print axioms fixed_section_PA
#print axioms realization
#print axioms recursion_PA
#print axioms predicate_section
#print axioms arithmetization
#print axioms pointwise_noncongruence_of_re_theorems
#print axioms pointwise_noncongruence
#print axioms no_pointwise_composition
#print axioms independent_assignment
#print axioms split_assignment
#print axioms SectionMorphism.parameter_total
#print axioms SectionMorphism.evaluator_isTuring
#print axioms SectionMorphism.parameter_application
#print axioms SectionMorphism.diagonal_application
#print axioms SectionMorphism.even_domain
#print axioms SectionMorphism.odd_domain
#print axioms SectionMorphism.sentence_composite
#print axioms SectionMorphism.sentence_value
#print axioms SectionMorphism.signed_sentences

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.ChosenTrace
