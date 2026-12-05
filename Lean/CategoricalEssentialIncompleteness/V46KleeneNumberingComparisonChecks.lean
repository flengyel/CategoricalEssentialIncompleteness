/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46BoundedHistoryCertificates
public import CategoricalEssentialIncompleteness.V46NumberingRepresentationObstruction

/-! # Comparison of the two program numberings in Section 6.1 -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneNumberingComparisonChecks

example (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e x y : M) :
    (∃ h : M, (KleeneComputation.trace BoundedHistoryCertificates.computation
      BoundedHistoryCertificates.outputGraph).val.Evalb ![e,x,h,y]) ↔
    UniformTrace.graph.val.Evalb ![e,x,y] :=
  (KleeneComputation.graph_eval _ _ _ _ _).symm.trans (BoundedHistoryCertificates.least_graph e x y)

example (K : 𝚺₀.Semisentence 3) (U : Graph) (S : 𝚺₁.Semisentence 3) (v e x q : ℕ) :
    (𝗣𝗔 ⊢ (NumberingRepresentationObstruction.numeralComparison K e x q).val) ∧
    (𝗣𝗔 ⊬ KleeneComputation.reverseSentence
      (KleeneComputation.graph (NumberingRepresentationObstruction.restrictedTest K) U) S v) :=
  ⟨NumberingRepresentationObstruction.numeral_test_PA K e x q,
    NumberingRepresentationObstruction.reverse_unprovable K U S v⟩

#print axioms BoundedHistoryCertificates.matrix_eval
#print axioms BoundedHistoryCertificates.outputs_agree
#print axioms BoundedHistoryCertificates.least_graph_PA
#print axioms KleeneComputation.historyIndex_primrec
#print axioms KleeneComputation.trace_comparison_PA
#print axioms KleeneComputation.pairedHistory_functional
#print axioms KleeneComputation.reverse_at_program
#print axioms KleeneComputation.reverse_of_realization
#print axioms KleeneComputation.realization_of_recursion
#print axioms KleeneComputation.round_trips_PA
#print axioms NumberingRepresentationObstruction.numeral_test_PA
#print axioms NumberingRepresentationObstruction.standard_graph
#print axioms NumberingRepresentationObstruction.standard_trace
#print axioms NumberingRepresentationObstruction.coverage_unprovable
#print axioms NumberingRepresentationObstruction.exists_uncovered_input
#print axioms NumberingRepresentationObstruction.reverse_unprovable

end CategoricalEssentialIncompleteness.V46.KleeneNumberingComparisonChecks
