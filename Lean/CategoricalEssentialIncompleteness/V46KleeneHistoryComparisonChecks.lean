/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneHistoryComparison

/-! # First-computation codes and the histories of their simulating programs -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition.ProofSearch
open CategoricalEssentialIncompleteness.V46
open CategoricalEssentialIncompleteness.V46.KleeneComputation
variable (K : 𝚺₀.Semisentence 3) (U : Graph) (hU : 𝗣𝗔 ⊢ functionalSentence U)

example : Primrec (historyIndex K U (M := ℕ)) := historyIndex_primrec K U

example : 𝗣𝗔 ⊢ comparisonSentence K U := trace_comparison_PA K U hU

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (e x h y : M) : (trace K U).val.Evalb ![e,x,h,y] ↔
    (K.val.Evalb ![e,x,h] ∧ ∀ q < h, ¬ K.val.Evalb ![e,x,q]) ∧ U.val.Evalb ![h,y] := by
  rw [trace_eval,least_eval]

example (e x y : M) : (∃ h : M, (trace K U).val.Evalb ![e,x,h,y]) ↔
    ∃ t : M, UniformTrace.traceFormula.val.Evalb ![historyIndex K U e,x,t] ∧ UniformTrace.out t = y :=
  trace_comparison K U hU e x y
