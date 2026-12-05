/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46UniformTraceModelHistory
public import CategoricalEssentialIncompleteness.V46FiniteSigmaOne

/-! # Finite computations of the history evaluator

For program `e` and input `x`, a successful computation records the rows of the
evaluator table through the first successful stage, followed by the numerical
output. Each recorded row is computed from the preceding rows. The final
lookup reads the entry at `x` in the row for that stage and program.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open Nat.ArithPart₁ CategoricalRiceShapiro.ArithmeticCode CategoricalRiceShapiro.Evaluator
open FailureOfComposition.ConcreteEvaluator

namespace CategoricalEssentialIncompleteness.V46.EvaluatorComputationSequences

open UniformTrace UniformTrace.ModelHistory

def computationSequence : 𝚺₁.Semisentence 4 := let H := historyGraph
  let V := evalnGraphFormula
  .mkSigma “e x v y. ∃ s a b row l, !pairDef.val a s e ∧
    !H.val b (a + 1) ∧ !nthDef.val row b a ∧ !lenDef.val l row ∧ x < l ∧
    !nthDef.val (y + 1) row x ∧ !concatDef.val v b y ∧ ∀ r < s, !V.val 0 r e x”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory (U := 𝗜𝚺 1) inferInstance
local instance : DecidableEq M := Classical.decEq M
local instance : DecidableLT M := Classical.decRel _

private theorem successful_lookup (s e x y : M) :
    stageValue s e x = y + 1 ↔
      x < len (nth (history (⟪s,e⟫ + 1)) ⟪s,e⟫) ∧
      nth (nth (history (⟪s,e⟫ + 1)) ⟪s,e⟫) x = y + 1 := by
  rw [stageValue_eq_lookup]
  by_cases hx : x < len (nth (history (⟪s,e⟫ + 1)) ⟪s,e⟫) <;> simp [lookup, hx]

theorem computationSequence_eval (e x v y : M) :
    computationSequence.val.Evalb ![e,x,v,y] ↔ ∃ s : M,
      v = concat (history (⟪s,e⟫ + 1)) y ∧ stageValue s e x = y + 1 ∧
      ∀ r < s, stageValue r e x = 0 := by
  have h : computationSequence.val.Evalb ![e,x,v,y] ↔ ∃ s : M,
      x < len (nth (history (⟪s,e⟫ + 1)) ⟪s,e⟫) ∧
      y + 1 = nth (nth (history (⟪s,e⟫ + 1)) ⟪s,e⟫) x ∧
      v = concat (history (⟪s,e⟫ + 1)) y ∧ ∀ r < s, 0 = stageValue r e x := by
    simp [computationSequence, concat_defined.iff]
  rw [h]
  apply exists_congr
  intro s
  rw [successful_lookup]
  constructor
  · rintro ⟨hx, hy, hv, hr⟩
    exact ⟨hv, ⟨hx, hy.symm⟩, fun r h => (hr r h).symm⟩
  · rintro ⟨hv, ⟨hx, hy⟩, hr⟩
    exact ⟨hx, hy.symm, hv, fun r h => (hr r h).symm⟩

theorem graph_iff_computationSequence (e x y : M) : UniformTrace.graph.val.Evalb ![e,x,y] ↔
    ∃ v : M, computationSequence.val.Evalb ![e,x,v,y] := by
  rw [graph_iff_trace]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hs, hr⟩ := (traceFormula_eval e x t).mp ht
    exact ⟨_, (computationSequence_eval e x _ _).mpr ⟨π₁ t, rfl, hs, hr⟩⟩
  · rintro ⟨v, hv⟩
    obtain ⟨s, _, hs, hr⟩ := (computationSequence_eval e x v y).mp hv
    exact ⟨⟪s,y⟫, (traceFormula_eval e x _).mpr (by simpa only [pi₁_pair, out, pi₂_pair] using And.intro hs hr), by simp [out]⟩

/-- Read the last element of a nonempty internal vector. -/
def lastItem (v : M) : M := nth v (len v - 1)

theorem final_item (e x v y : M) (hv : computationSequence.val.Evalb ![e,x,v,y]) :
    lastItem v = y := by
  obtain ⟨s, rfl, _, _⟩ := (computationSequence_eval e x v y).mp hv
  simp only [lastItem, len_concat, add_sub_self, concat_nth_len]

/-- The row appended at time `i` is the result of the evaluator's row program
on the history available at time `i`. -/
theorem history_row (i : M) :
    Semiformula.Evalb (nth (history (i+1)) i :> ![i,history i])
      (code (codeEvaluatorRow (Code.proj (1 : Fin 2)))) := by
  obtain ⟨prev, hprev, hstep⟩ := eval_codePrec_succ (codeListNil (n := 0))
    (codeEvaluatorTableStep (Code.proj (1 : Fin 2))) i (history (i+1)) ![] (history_spec (i+1))
  have hp : prev = history i := eval_unique hprev (history_spec i)
  subst prev
  have hproj : Semiformula.Evalb (history i :> ![i,history i])
      (code (Code.proj (1 : Fin 2))) := (eval_proj_iff _ _ _).mpr rfl
  obtain ⟨row, hrow⟩ := eval_codeEvaluatorRow_exists_of_value _ (history i) ![i,history i] hproj
  have htable := UniformTrace.ModelLists.snoc_value_eq (Code.proj (1 : Fin 2))
    (codeEvaluatorRow (Code.proj (1 : Fin 2))) (history i) row (history (i+1))
    ![i,history i] hproj hrow hstep
  rwa [htable, concat_nth_len' _ _ (len_history i)]

theorem recorded_row (e x v y i : M) (hv : computationSequence.val.Evalb ![e,x,v,y])
    (hi : i + 1 < len v) :
    Semiformula.Evalb (nth v i :> ![i,history i])
      (code (codeEvaluatorRow (Code.proj (1 : Fin 2)))) := by
  obtain ⟨s, rfl, _, _⟩ := (computationSequence_eval e x v y).mp hv
  have hi' : i < ⟪s,e⟫ + 1 := by simpa using hi
  rw [concat_nth_lt _ _ (by simpa using hi'),
    history_nth_stable (i + 1) (⟪s,e⟫ + 1) i (Arithmetic.succ_le_iff_lt.mpr hi') (by simp)]
  exact history_row i

end Models

def sequenceGraphSentence : ArithmeticSentence := let H := UniformTrace.graph
  “∀ e x y, !H.val e x y ↔ ∃ v, !computationSequence.val e x v y”

theorem sequence_graph_PA : 𝗣𝗔 ⊢ sequenceGraphSentence := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff, sequenceGraphSentence] using graph_iff_computationSequence (M := M)

end CategoricalEssentialIncompleteness.V46.EvaluatorComputationSequences
