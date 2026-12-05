/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneDeductionRecordStages

/-! # Stage comparison for a convergent equational program -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionRecord

example : 𝗣𝗔 ⊢ stageOrder firstStage (KleeneComputation.trace computation outputGraph) := stage_order_PA

example :
    let e : ℕ := GroundSection.program 0 1
    firstStage.val.Evalb ![e,0,e,1] ∧ ∃ q : ℕ, e < q ∧
      (KleeneComputation.trace computation outputGraph).val.Evalb ![e,0,q,1] :=
  singleton_stages 0 1

#print axioms deduction_lt_record
#print axioms original_stage_lt
#print axioms singleton_stages
#print axioms stage_order_PA

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionRecord
