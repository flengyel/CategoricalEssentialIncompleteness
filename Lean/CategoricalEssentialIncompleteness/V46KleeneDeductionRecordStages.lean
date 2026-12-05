/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedDeductionRecords
public import CategoricalEssentialIncompleteness.V46KleeneGroundSectionPA

/-! # First successful stages in the two equational trace presentations

The bounded computation record stores the original deduction as a field.
Pairing that positive number with its matrix witness strictly increases
it. This distinguishes the two first-successful-stage numbers of Section
6.1 for every convergent program, including the singleton system.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionRecord
open KleeneEquational.Arithmetic

local notation "R" => KleeneComputation.trace computation outputGraph

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem deduction_lt_record {e x q : M} (hq : computation.val.Evalb ![e,x,q]) :
    deduction q < q := by
  have h := ((firstStage_eval _ _ _ _).mp (projection hq)).1
  have hp : 0 < deduction q := by
    rcases (derives_iff _ _).mp h.1.1 with hi | ⟨hu, _⟩ | ⟨hb, _, _⟩
    · exact (power_pos 2 _ (by norm_num)).trans_eq hi.2.symm
    · exact unaryNode_pos hu
    · exact binaryNode_pos hb
  have hpair : ⟪deduction q, witness q⟫ = π₁ (π₂ q) := pair_unpair _
  exact ((lt_pair_left_of_pos hp (witness q)).trans_eq hpair).trans_le
    ((pi₁_le_self (π₂ q)).trans (pi₂_le_self q))

theorem original_stage_lt {e x h q y v : M}
    (hs : firstStage.val.Evalb ![e,x,h,y]) (ht : (R).val.Evalb ![e,x,q,v]) : h < q := by
  have hq := ((trace_eval _ _ _ _).mp ht).1
  have he := firstAccepted_unique ((firstStage_eval _ _ _ _).mp hs).1
    ((firstStage_eval _ _ _ _).mp (projection hq)).1
  exact he.trans_lt (deduction_lt_record hq)

/-- On input `x` the singleton system for output `y` has its own number as
the first deduction. The bounded computation test first succeeds later. -/
theorem singleton_stages (x y : M) :
    let e := GroundSection.program x y
    firstStage.val.Evalb ![e,x,e,y] ∧ ∃ q : M, e < q ∧ (R).val.Evalb ![e,x,q,y] := by
  let e := GroundSection.program x y
  obtain ⟨h, ha, hy⟩ := (computationGraph_eval e x y).mp
    ((GroundSection.evaluation_at x y y).mpr rfl)
  have he : h = e := firstAccepted_unique ha (GroundSection.least_computation x y)
  rw [he] at hy
  have hs : firstStage.val.Evalb ![e,x,e,y] := (firstStage_eval _ _ _ _).mpr
    ⟨GroundSection.least_computation x y, hy⟩
  obtain ⟨q, hq, _⟩ := (source_trace_iff e x e y).mp hs
  exact ⟨hs, q, original_stage_lt hs hq, hq⟩

end Models

def stageOrder (S T : 𝚺₁.Semisentence 4) : ArithmeticSentence :=
  “∀ e x h q y v, !S.val e x h y → !T.val e x q v → h < q”

theorem stage_order_PA : 𝗣𝗔 ⊢ stageOrder firstStage R := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h (e x d q y v : M) (hs : firstStage.val.Evalb ![e,x,d,y]) (ht : (R).val.Evalb ![e,x,q,v]) :=
    original_stage_lt hs ht
  simpa [models_iff, stageOrder] using h

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionRecord
