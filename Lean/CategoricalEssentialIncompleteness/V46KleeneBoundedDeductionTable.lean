/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneDeductionFixedPointPA
public import CategoricalEssentialIncompleteness.V46KleenePrincipalCoordinatesPA

/-! # Bounded tables for Kleene's deduction predicate on its original argument

In Df12 a premise number is an exponent in the prime factorization of its
parent. To check a proposed deduction numbered `w`, a bit for each number
through the binary logarithm of `w` therefore suffices. The existential
table bound is a term in `w` even in a nonstandard model of PA.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedDeductionTable
open KleeneEquational.Arithmetic

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

private theorem exp_le_power (b j : M) (hb : 2 ≤ b) : Exp.exp j ≤ power b j := by
  induction j using ISigma1.sigma1_succ_induction
  · let P : 𝚺₁.Semiformula M 3 := powerGraph.rew Rew.emb
    let E : 𝚺₀.Semiformula M 2 := expDef.rew Rew.emb
    refine ⟨.mkSigma “j. ∃ a c, !E.val a j ∧ !P.val c j &b ∧ a ≤ c”, ?_⟩
    intro v
    simp [P, E]
  case zero => simp
  case succ j ih =>
    rw [exp_succ, power_succ, mul_comm (2:M)]
    exact mul_le_mul ih hb (by norm_num) (by simp)

theorem coordinate_le_log {w : M} (hw : 0 < w) (i : M) : coordinate i w ≤ log w := by
  obtain ⟨m, hm, _⟩ := ((exponentGraph_eval _ _ _).mp (coordinate_spec i w)).resolve_left
    (fun h => hw.ne' h.1) |>.2
  have hmpos : 0 < m := pos_iff_ne_zero.mpr (fun h => hw.ne' (hm.trans (by rw [h, mul_zero])))
  have hb : 2 ≤ primeAt i := FFL.FirstOrder.Arithmetic.one_lt_iff_two_le.mp (primeAt_isPrime i).1
  have hp := power_pos (primeAt i) (coordinate i w) (_root_.zero_lt_one.trans (primeAt_isPrime i).1)
  apply (exp_le_iff_le_log hw).mp
  exact (exp_le_power _ _ hb).trans
    ((le_mul_of_one_le_right hp.le (FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp hmpos)).trans_eq hm.symm)

private theorem rule_mono_on_premises {z w : M} {S T : Set M}
    (h : ∀ n < w, n ≤ log w → n ∈ S → n ∈ T) : deductionRule z S w → deductionRule z T w := by
  rintro (hi | ⟨s, hs, hu, hm⟩ | ⟨s, hs, t, ht, hb, hm, hn⟩)
  · exact .inl hi
  · have hlog : s ≤ log w := hu.1.trans_le (coordinate_le_log (unaryNode_pos hu.2) 1)
    exact .inr (.inl ⟨s, hs, hu, h s hs hlog hm⟩)
  · have hw := binaryNode_pos hb.2.2
    have hlog : s ≤ log w := hb.1.trans_le (coordinate_le_log hw 1)
    have htlog : t ≤ log w := hb.2.1.trans_le (coordinate_le_log hw 2)
    exact .inr (.inr ⟨s, hs, t, ht, hb, h s hs hlog hm, h t ht htlog hn⟩)

private theorem rule_iff (z w C : M)
    (h : ∀ n < w, n ≤ log w → (n ∈ C ↔ derives z n)) :
    deductionRule z {n | n ∈ C} w ↔ derives z w := by
  rw [derives_rule z w]
  exact ⟨rule_mono_on_premises (fun n hn hl => (h n hn hl).mp),
    rule_mono_on_premises (fun n hn hl => (h n hn hl).mpr)⟩

def rows (z l C : M) : Prop := ∀ n ≤ l, n ∈ C ↔ deductionRule z {m | m ∈ C} n

private theorem rows_agree {z l C : M} (hc : rows z l C) (n : M) :
    n ≤ l → (n ∈ C ↔ derives z n) := by
  induction n using ISigma1.sigma1_order_induction
  · let D : 𝚺₁.Semiformula M 2 := deductionTest.sigma.rew Rew.emb
    let P : 𝚷₁.Semiformula M 2 := deductionTest.pi.rew Rew.emb
    refine ⟨.mkSigma “n. n ≤ &l → ((n ∈ &C → !D.val n &z) ∧ (!P.val n &z → n ∈ &C))”, ?_⟩
    intro v
    simp [D, P, iff_iff_implies_and_implies]
  case ind n ih =>
    intro hn
    exact (hc n hn).trans (rule_iff z n C (fun i hi _ => ih i hi (hi.le.trans hn)))

theorem derives_iff_table (z w : M) :
    derives z w ↔ ∃ C < 2*(w+1), rows z (log w) C ∧ deductionRule z {n | n ∈ C} w := by
  constructor
  · intro hw
    let D : 𝚺₁.Semiformula M 2 := deductionTest.sigma.rew Rew.emb
    have hd : 𝚺₁-Predicate (fun n : M => derives z n) :=
      ⟨.mkSigma “n. !D.val n &z”, by intro v; simp [D]⟩
    obtain ⟨C, hC, mem⟩ := finset_comprehension₁ hd (log w+1)
    have bit (n : M) (hn : n ≤ log w) : n ∈ C ↔ derives z n :=
      mem n (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mpr hn)
    have bound : Exp.exp (log w+1) ≤ 2*(w+1) := by
      rw [exp_succ]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      by_cases hz : w=0
      · simp [hz]
      · exact (exp_log_le_self (pos_iff_ne_zero.mpr hz)).trans (by simp)
    refine ⟨C, hC.trans_le bound, ?_, (rule_iff z w C (fun i _ hi => bit i hi)).mpr hw⟩
    intro n hn
    exact (bit n hn).trans (rule_iff z n C (fun i hi _ => bit i (hi.le.trans hn))).symm
  · rintro ⟨C, _, hc, hw⟩
    exact (rule_iff z w C (fun i _ hi => rows_agree hc i hi)).mp hw

end Models

/-- The argument `w` is the original number of the deduction. A bounded
test of one rule application produces a bounded test of Df12. -/
def test (R : 𝚺₀.Semisentence 3) : 𝚺₀.Semisentence 2 := .mkSigma
  “w z. ∃ l < w+1, !logDef.val l w ∧ ∃ C < 2*(w+1),
    (∀ n < l+1, (n ∈ C ↔ !R.val z n C)) ∧ !R.val z w C”

theorem test_eval (R : 𝚺₀.Semisentence 3) {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (hR : ∀ z w C : M, R.val.Evalb ![z,w,C] ↔ deductionRule z {n | n ∈ C} w) (z w : M) :
    (test R).val.Evalb ![w,z] ↔ derives z w := by
  let : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
  simpa [test, rows, hR, FFL.FirstOrder.Arithmetic.lt_succ_iff_le] using
    (derives_iff_table z w).symm

def oneStep (I U : 𝚺₀.Semisentence 2) (B : 𝚺₀.Semisentence 3) : 𝚺₀.Semisentence 3 := .mkSigma
  “z w C. !I.val z w ∨ (∃ s<w, !U.val w s ∧ s∈C) ∨
    ∃ s<w, ∃ t<w, !B.val w s t ∧ s∈C ∧ t∈C”

theorem test_of_rules (I U : 𝚺₀.Semisentence 2) (B : 𝚺₀.Semisentence 3)
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (hi : ∀ z w : M, I.val.Evalb ![z,w] ↔ isInitial z w)
    (hu : ∀ w s : M, U.val.Evalb ![w,s] ↔ s=coordinate 1 w ∧ unaryNode w s)
    (hb : ∀ w s t : M, B.val.Evalb ![w,s,t] ↔
      s=coordinate 1 w ∧ t=coordinate 2 w ∧ binaryNode w s t) (z w : M) :
    (test (oneStep I U B)).val.Evalb ![w,z] ↔ derives z w :=
  test_eval _ (fun _ _ _ => by simp [oneStep, deductionRule, hi, hu, hb]) z w

/-- Bounded minimization retains the number of the first successful deduction. -/
def first (D : 𝚺₀.Semisentence 2) (Q : 𝚺₀.Semisentence 3) : 𝚺₀.Semisentence 3 := .mkSigma
  “z x w. (!D.val w z ∧ !Q.val z x w) ∧ ∀ t<w, ¬(!D.val t z ∧ !Q.val z x t)”

theorem first_eval (D : 𝚺₀.Semisentence 2) (Q : 𝚺₀.Semisentence 3)
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (hd : ∀ w z : M, D.val.Evalb ![w,z] ↔ derives z w)
    (hq : ∀ z x w : M, Q.val.Evalb ![z,x,w] ↔ coordinateConclusion z x w) (z x w : M) :
    (first D Q).val.Evalb ![z,x,w] ↔ firstAccepted z x w := by
  simpa [first, hd, hq, -not_and, not_and_or] using (firstAccepted_coordinates z x w).symm

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedDeductionTable
