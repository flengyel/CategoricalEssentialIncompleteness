/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneDeductionRecordApplications

/-! # The first raw deduction in a bounded computation record -/

@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionRecord

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (e x h y : M) : firstStage.val.Evalb ![e,x,h,y] ↔
    ∃ q : M, (KleeneComputation.trace computation outputGraph).val.Evalb ![e,x,q,y] ∧
      deductionField.val.Evalb ![h,q] := source_trace_iff e x h y

example : 𝗣𝗔 ⊢ comparisonSentence firstStage (KleeneComputation.trace computation outputGraph)
    deductionField graph computationGraph := comparison_PA

example (q : M) (h : ¬valid.val.Evalb ![q]) : readOutput q=0 := read_invalid q h
example : 𝗣𝗔 ⊢ readerTotal outputGraph := reader_total_PA
example : Primrec (readOutput : ℕ → ℕ) := output_primrec

#print axioms computation_unique
#print axioms lift
#print axioms projection
#print axioms comparison_PA
#print axioms computation_primrec
#print axioms output_primrec
#print axioms reader_total_PA
#print axioms indexed_axioms
#print axioms direct_sentences

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionRecord
