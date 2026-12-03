/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46UniformTracePrimitiveBuilders

/-! # The least Kleene computation in Section 6.1

The bounded formula `K(e,x,q)` tests a computation and the graph `U(q,y)` reads
its output. A successful first stage has the same number as the least accepted
computation. Program indices, inputs and stages vary inside the arithmetic model.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch FailureOfComposition.ConcreteEvaluator
namespace CategoricalEssentialIncompleteness.V46.KleeneComputation

variable (K : 𝚺₀.Semisentence 3) (U : Graph)

def least : 𝚺₀.Semisentence 3 := .mkSigma “e x q. !K.val e x q ∧ ∀ r < q, ¬!K.val e x r”

def stage : 𝚺₁.Semisentence 4 := let L := least K
  .mkSigma “e x h o. (o = 0 ∧ ∀ q < h+1, ¬!K.val e x q) ∨
    ∃ q y, q < h+1 ∧ !L.val e x q ∧ !U.val q y ∧ o = y+1”

/-- For program `e` and input `x`, the trace records the least accepted computation `h` and its output `y`. -/
def trace : 𝚺₁.Semisentence 4 := let S := stage K U
  .mkSigma “e x h y. !S.val e x h (y+1) ∧ ∀ s < h, !S.val e x s 0”

def graph : 𝚺₁.Semisentence 3 := let L := least K
  .mkSigma “e x y. ∃ q, !L.val e x q ∧ !U.val q y”

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
@[simp] theorem least_eval (e x q : M) : (least K).val.Evalb ![e,x,q] ↔
    K.val.Evalb ![e,x,q] ∧ ∀ r < q, ¬ K.val.Evalb ![e,x,r] := by simp [least]

theorem least_unique (e x a b : M)
    (ha : (least K).val.Evalb ![e,x,a]) (hb : (least K).val.Evalb ![e,x,b]) : a = b := by
  rw [least_eval] at ha hb
  rcases lt_trichotomy a b with hab | hab | hba
  · exact (hb.2 a hab ha.1).elim
  · exact hab
  · exact (ha.2 b hba hb.1).elim

theorem stage_zero (e x h : M) : (stage K U).val.Evalb ![e,x,h,0] ↔
    ∀ q ≤ h, ¬ K.val.Evalb ![e,x,q] := by
  simp [stage,Arithmetic.lt_succ_iff_le]

theorem stage_succ (e x h y : M) : (stage K U).val.Evalb ![e,x,h,y+1] ↔
    ∃ q ≤ h, (least K).val.Evalb ![e,x,q] ∧ U.val.Evalb ![q,y] := by
  simp [stage,Arithmetic.lt_succ_iff_le]

theorem trace_eval (e x h y : M) : (trace K U).val.Evalb ![e,x,h,y] ↔
    (least K).val.Evalb ![e,x,h] ∧ U.val.Evalb ![h,y] := by
  have he : (trace K U).val.Evalb ![e,x,h,y] ↔
      (∃ q ≤ h, (least K).val.Evalb ![e,x,q] ∧ U.val.Evalb ![q,y]) ∧
        ∀ s < h, ∀ q ≤ s, ¬ K.val.Evalb ![e,x,q] := by simp [trace,stage_succ,stage_zero]
  rw [he]
  constructor
  · rintro ⟨⟨q,hqh,hq,hy⟩,hz⟩
    have heq : q = h := le_antisymm hqh (le_of_not_gt fun hlt =>
      hz q hlt q le_rfl ((least_eval K e x q).mp hq).1)
    simpa only [heq] using And.intro hq hy
  · rintro ⟨hq,hy⟩
    exact ⟨⟨h,le_rfl,hq,hy⟩,fun _ hs q hqs => ((least_eval K e x h).mp hq).2 q (lt_of_le_of_lt hqs hs)⟩

@[simp] theorem graph_eval (e x y : M) :
    (graph K U).val.Evalb ![e,x,y] ↔ ∃ h : M, (trace K U).val.Evalb ![e,x,h,y] := by
  simp [graph,trace_eval]

/-- With a total output reader and deterministic computation outputs, every
accepted computation yields the output of the least one. -/
theorem graph_iff_computation (e x y : M)
    (read : ∀ q : M, ∃ z : M, U.val.Evalb ![q,z])
    (det : ∀ q r z w : M, K.val.Evalb ![e,x,q] → K.val.Evalb ![e,x,r] →
      U.val.Evalb ![q,z] → U.val.Evalb ![r,w] → z = w) :
    (graph K U).val.Evalb ![e,x,y] ↔ ∃ q : M, K.val.Evalb ![e,x,q] ∧ U.val.Evalb ![q,y] := by
  simp only [graph_eval,trace_eval]
  constructor
  · rintro ⟨h,hh,hy⟩
    exact ⟨h,((least_eval K e x h).mp hh).1,hy⟩
  · rintro ⟨q,hq,hy⟩
    let : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
    have hdef : 𝚺₁.DefinablePred (fun r : M => K.val.Evalb ![e,x,r]) := by
      let K' : 𝚺₀.Semiformula M 3 := K.rew Rew.emb
      exact ⟨.mkSigma “r. !K'.val &e &x r”,by intro v; simp [K']⟩
    obtain ⟨h,hh,hm⟩ := InductionOnHierarchy.least_number 𝚺 1 hdef hq
    obtain ⟨z,hz⟩ := read h
    exact ⟨h,(least_eval K e x h).mpr ⟨hh,hm⟩,by simpa only [det h q z y hh hq hz hy] using hz⟩

end CategoricalEssentialIncompleteness.V46.KleeneComputation
