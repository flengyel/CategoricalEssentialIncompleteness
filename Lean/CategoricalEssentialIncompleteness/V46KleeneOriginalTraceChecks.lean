/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneOriginalPresentation
public import CategoricalEssentialIncompleteness.V46KleeneOriginalNativeParameter
public import CategoricalEssentialIncompleteness.V46KleeneOriginalProofPullback

/-! # Kleene computation stages, specialization, and independent sentences -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalTrace
open KleeneEquational.Arithmetic
open KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch PrintedSentenceMorphism
local notation "K" => BoundedRules.firstTest
local notation "U" => BoundedValidity.output

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example : 𝚺₀.Semisentence 3 := K
example : 𝚺₀.Semisentence 2 := U
example : Primrec outputValue := output_primrec
example : NumberingRepresentationObstruction.binumerates K K := binumerates_K
example : outputValue 32=0 ∧ rawOutput 32=1 := ⟨outputValue_thirtyTwo,rawOutput_thirtyTwo⟩
example (x y : M) : graph.val.Evalb ![GroundSection.program x y,x,y] :=
  (graph_at _ _ _).mpr ((GroundSection.evaluation_at x y y).mpr rfl)
example (e x h o : ℕ) : stage.val.Evalb ![e,x,h,o] ↔ o=FirstStage.numericalStage (e,x,h) :=
  OriginalStage.stage_nat U reads_output e x h o
example (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2) (h : 𝗣𝗔 ⊢ leastPresentationLaws C R) :
    𝗣𝗔 ⊢ sameStages (KleeneComputation.stage C (OriginalStage.reader R)) stage :=
  stages_of_least_PA C R h
example (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2) (h : 𝗣𝗔 ⊢ leastPresentationLaws C R) :
    𝗣𝗔 ⊢ ChosenTrace.agreement (presentation C R) := agreement_of_least_presentation C R h
example : 𝗣𝗔 ⊢ sameStages (KleeneComputation.stage BoundedRules.acceptedTest
    (OriginalStage.reader BoundedRules.outputNumeral)) stage := stages_of_least_PA _ _ df13_least_PA
example : 𝗣𝗔 ⊢ ChosenTrace.agreement (presentation BoundedRules.acceptedTest BoundedRules.outputNumeral) :=
  agreement_of_least_presentation _ _ df13_least_PA
example : 𝗣𝗔 ⊢ sameStages (KleeneComputation.stage BoundedRules.acceptedTest (OriginalStage.reader U)) stage :=
  stages_of_least_PA _ _ df13_total_reader_PA
example : (∃ q : ℕ, BoundedRules.acceptedTest.val.Evalb ![GroundSection.twoFacts 0 0 1,0,q] ∧
      BoundedRules.outputNumeral.val.Evalb ![q,1]) ∧
    ¬ graph.val.Evalb ![GroundSection.twoFacts (0:ℕ) 0 1,0,1] := raw_existential_output 0
example : 𝗣𝗔 ⊢ ∼(existentialGraphLaw BoundedRules.acceptedTest U graph) := raw_existential_law_fails_PA
example (e x h y : M) : trace.val.Evalb ![e,x,⟪h,y⟫] ↔
    firstAccepted e x h ∧ rawOutputGraph.val.Evalb ![h,y] := trace_at e x h y
example (e x y : M) : graph.val.Evalb ![e,x,y] ↔ ∃ h : M, (K).val.Evalb ![e,x,h] ∧ (U).val.Evalb ![h,y] :=
  passing_at e x y
example : 𝗣𝗔 ⊢ traceLaws stage trace graph K U := stages_PA
example : 𝗣𝗔 ⊢ compilationSentence (historyIndexGraph deductionTrace) trace := forward_trace_PA
example : 𝗣𝗔 ⊢ compilationSentence (historyIndexGraph computationGraph) graph := forward_graph_PA
example : Primrec₂ (EquationalParameters.specialize (M:=ℕ)) := EquationalParameters.specialize_primrec
example : Primrec₂ (PrintedEvaluation.compose (M:=ℕ)) := PrintedEvaluation.compose_primrec
example (e : ℕ) : 𝗣𝗔 ⊢ TranslatedEvaluation.fixedSectionLaws graph EquationalParameters.specializationGraph
    (PrintedEvaluation.sectionIndex e) e := fixed_section_PA e

open CategoryTheory CategoryTheory.PCategoryStruct FailureOfComposition.TypedProgramCategory

example (d : ℕ) (hd : SectionMorphism.numerical d = diag (omegaObject 𝗣𝗔) ≫ SectionMorphism.evaluator) :
    let a := ChosenTrace.signedSearchIndex graph d
    ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system (KleeneIndexedTheories.axioms graph e)) →
      KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms graph e)
        (theta graph d (EquationalParameters.specialize a e)) :=
  (signed_at_diagonal d hd).2.2

example (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] {P Fm S : SyntacticPredicates.PredicateCategory T}
    (c : P ⟶ Fm) (j : S ⟶ Fm) [Mono j] :
    CategoryTheory.Iso (C := SyntacticPredicates.PredicateCategory T)
      (ProofCodes.filtered T j (ProofCodes.index T c)) (Limits.pullback c j) :=
  ProofCodes.pullbackIso T c j _ (ProofCodes.index_represents T c)

example : ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence graph d) ∧ searchLaws graph d (ChosenTrace.provability graph) a ∧
    (∀ e : ℕ, word (interpretation.map (SectionMorphism.sentenceMorphism graph d a) (point e)) =
      theta graph d (EquationalParameters.specialize a e)) ∧
    ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system (KleeneIndexedTheories.axioms graph e)) →
      KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms graph e)
        (theta graph d (EquationalParameters.specialize a e)) := signed_sentences

#print axioms OriginalStage.computation_primrec
#print axioms output_primrec
#print axioms output_numeral
#print axioms binumerates_K
#print axioms invalid_at_thirtyTwo
#print axioms default_at_thirtyTwo
#print axioms stages_PA
#print axioms Pairing.recode
#print axioms Pairing.parameter_primrec
#print axioms Pairing.parameter_PA
#print axioms Pairing.exponential_unique
#print axioms Pairing.native_unique
#print axioms Pairing.two_pairings
#print axioms Pairing.signed_word
#print axioms forward_trace
#print axioms forward_graph
#print axioms reverse_graph
#print axioms forward_trace_PA
#print axioms forward_graph_PA
#print axioms reverse_graph_PA
#print axioms composition_trace
#print axioms agreement_PA
#print axioms evaluation_PA
#print axioms fixed_section_PA
#print axioms SectionMorphism.represents_diagonal
#print axioms arrow_equality
#print axioms extension_hom
#print axioms ProofCodes.index_represents
#print axioms ProofCodes.filtered_index_PA
#print axioms ProofCodes.range_iff
#print axioms ProofCodes.filtered_arrow_eq
#print axioms ProofCodes.filtered_range
#print axioms ProofCodes.pullbackIso
#print axioms ProofCodes.first_projection
#print axioms ProofCodes.second_projection
#print axioms ProofCodes.first_value
#print axioms ProofCodes.second_value
#print axioms ProofCodes.second_program
#print axioms signed_at_diagonal
#print axioms signed_sentences
#print axioms agreement_of_presentation
#print axioms stages_of_least_PA
#print axioms trace_code_of_least
#print axioms agreement_of_least_presentation
#print axioms deterministic_outputs_PA
#print axioms df13_least_PA
#print axioms df13_total_reader_PA
#print axioms raw_second_deduction
#print axioms raw_existential_output
#print axioms raw_existential_total_output
#print axioms raw_existential_law_fails_PA
#print axioms binumeration_without_section

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalTrace
