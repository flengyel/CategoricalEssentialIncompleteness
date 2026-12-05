/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneLeastComputation

/-! # Taking the least code of an equational deduction

Kleene, *Introduction to Metamathematics*, §57, defines the predicate
`T` by taking the least code of a successful deduction. A second least-code
test therefore leaves its graph unchanged. Shifting every computation code
by one changes the stage of first success and preserves evaluation at the
same program index. Both facts hold for arbitrary internal indices in PA.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition.ProofSearch

namespace CategoricalEssentialIncompleteness.V46.KleeneComputation

variable (K : 𝚺₀.Semisentence 3) (U : Graph)

def leastDeductionSentence : ArithmeticSentence := let T := least K
  let G := graph T U
  “∀ e x y, !G.val e x y ↔ ∃ q, !T.val e x q ∧ !U.val q y”

def shiftComputation : 𝚺₀.Semisentence 3 := .mkSigma
  “e x t. ∃ q < t, t = q + 1 ∧ !K.val e x q”

def shiftOutput : Graph := .mkSigma
  “t y. (t = 0 ∧ y = 0) ∨ ∃ q < t, t = q + 1 ∧ !U.val q y”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem least_idempotent (e x q : M) : (least (least K)).val.Evalb ![e,x,q] ↔
    (least K).val.Evalb ![e,x,q] := by
  rw [least_eval]
  exact ⟨And.left, fun h => ⟨h, fun r hr h' =>
    ((least_eval K e x q).mp h).2 r hr ((least_eval K e x r).mp h').1⟩⟩

theorem shift_least (e x t : M) : (least (shiftComputation K)).val.Evalb ![e,x,t] ↔
    ∃ q : M, t = q + 1 ∧ (least K).val.Evalb ![e,x,q] := by
  have hs (t : M) : (shiftComputation K).val.Evalb ![e,x,t] ↔
      ∃ q : M, t = q + 1 ∧ K.val.Evalb ![e,x,q] := by
    have h : (shiftComputation K).val.Evalb ![e,x,t] ↔
        ∃ q < t, t = q + 1 ∧ K.val.Evalb ![e,x,q] := by simp [shiftComputation]
    rw [h]
    constructor
    · rintro ⟨q,_,he,hq⟩
      exact ⟨q,he,hq⟩
    · rintro ⟨q,rfl,hq⟩
      exact ⟨q,by simp,rfl,hq⟩
  rw [least_eval]
  constructor
  · rintro ⟨ht,hfirst⟩
    obtain ⟨q,rfl,hq⟩ := (hs t).mp ht
    refine ⟨q,rfl,(least_eval K e x q).mpr ⟨hq,?_⟩⟩
    intro r hr h
    exact hfirst (r + 1) (add_lt_add_left hr 1) ((hs _).mpr ⟨r,rfl,h⟩)
  · rintro ⟨q,rfl,hq⟩
    obtain ⟨hq,hfirst⟩ := (least_eval K e x q).mp hq
    refine ⟨(hs _).mpr ⟨q,rfl,hq⟩,?_⟩
    intro t ht h
    obtain ⟨r,rfl,hr⟩ := (hs _).mp h
    exact hfirst r (by simpa using ht) hr

theorem shift_output_succ (q y : M) : (shiftOutput U).val.Evalb ![q+1,y] ↔ U.val.Evalb ![q,y] := by
  simp [shiftOutput]

theorem shift_graph (e x y : M) : (graph (shiftComputation K) (shiftOutput U)).val.Evalb ![e,x,y] ↔
    (graph K U).val.Evalb ![e,x,y] := by
  simp only [graph_eval, trace_eval]
  constructor
  · rintro ⟨t,ht,hy⟩
    obtain ⟨q,rfl,hq⟩ := (shift_least K e x t).mp ht
    exact ⟨q,hq,(shift_output_succ U q y).mp hy⟩
  · rintro ⟨q,hq,hy⟩
    exact ⟨q+1,(shift_least K e x _).mpr ⟨q,rfl,hq⟩,(shift_output_succ U q y).mpr hy⟩

end Models

theorem leastDeduction_PA : 𝗣𝗔 ⊢ leastDeductionSentence K U := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h (e x y : M) : (graph (least K) U).val.Evalb ![e,x,y] ↔
      ∃ q : M, (least K).val.Evalb ![e,x,q] ∧ U.val.Evalb ![q,y] := by
    simp only [graph_eval, trace_eval, least_idempotent]
  simpa [models_iff, leastDeductionSentence, -graph_eval, -least_eval] using h

def shiftSentence : ArithmeticSentence := let A := graph K U
  let B := graph (shiftComputation K) (shiftOutput U)
  “∀ e x y, !B.val e x y ↔ !A.val e x y”

theorem shift_PA : 𝗣𝗔 ⊢ shiftSentence K U := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff, shiftSentence, -graph_eval] using shift_graph K U (M := M)

end CategoricalEssentialIncompleteness.V46.KleeneComputation
