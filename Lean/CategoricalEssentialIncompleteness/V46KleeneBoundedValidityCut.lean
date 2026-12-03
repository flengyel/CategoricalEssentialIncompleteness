/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedTerms

/-! # The initial equations relevant to a bounded collection of deductions

The equation at an initial node of number at most `h` has number at most
`log h`. Replacing the equations on this interval by their membership
bits preserves every deduction whose original number is at most `h`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedValidity
open KleeneEquational.Arithmetic

def leaf : 𝚺₀.Semisentence 2 :=
  let V := BoundedPrimePower.valuation
  let E := BoundedTerm.equationTest
  let P := BoundedPrimePower.test
  .mkSigma “A w. ∃ c<w+1, !V.val c 2 w ∧ c∈A ∧ !E.val c ∧ !P.val w c 2”

def fromSet (U : 𝚺₀.Semisentence 2) (B : 𝚺₀.Semisentence 3) : 𝚺₀.Semisentence 2 :=
  BoundedDeductionTable.test (BoundedDeductionTable.oneStep leaf U B)

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance boundedValidityCutSigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

def agrees (z A h : M) : Prop := ∀ c≤log h, memberAt z c ↔ equationOK c ∧ c∈A

theorem equation_of_member {z c : M} (hc : memberAt z c) : equationOK c := by
  obtain ⟨hz,i,hi,rfl⟩ := hc
  exact hz.2.2 i hi

theorem coord_le (i w : M) : coordinate i w ≤ w := by
  by_cases hw : w=0
  · simp [hw,coordinate_at_zero]
  · exact (coordinate_lt (pos_iff_ne_zero.mpr hw) i).le

theorem slice (z h : M) : ∃ A<2*(h+1), agrees z A h := by
  let D : 𝚺₁.Semiformula M 2 := memberTest.sigma.rew Rew.emb
  have hm : 𝚺₁-Predicate (memberAt z) :=
    ⟨.mkSigma “c. !D.val &z c”,by intro v; simp [D]⟩
  obtain ⟨A,hs,mem⟩ := finset_comprehension₁ hm (log h+1)
  have bound : Exp.exp (log h+1) ≤ 2*(h+1) := by
    rw [exp_succ]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    by_cases zero : h=0
    · simp [zero]
    · exact (exp_log_le_self (pos_iff_ne_zero.mpr zero)).trans (by simp)
  refine ⟨A,hs.trans_le bound,?_⟩
  intro c hc
  have here := mem c (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mpr hc)
  exact ⟨fun hm => ⟨equation_of_member hm,here.mpr hm⟩,fun hm => here.mp hm.2⟩

theorem leaf_eval (A w : M) : leaf.val.Evalb ![A,w] ↔
    coordinate 0 w∈A ∧ equationOK (coordinate 0 w) ∧ w=power 2 (coordinate 0 w) := by
  have pw (c : M) := BoundedPrimePower.test_eval (2:M) c w (by norm_num)
  simp [leaf,BoundedTerm.val_two,BoundedTerm.equation_eval,pw,FFL.FirstOrder.Arithmetic.lt_succ_iff_le,coord_le]

theorem leaf_at {z A h w : M} (matchRows : agrees z A h) (hw : w≤h) :
    leaf.val.Evalb ![A,w] ↔ isInitial z w := by
  rw [leaf_eval]
  change (_ ∧ _ ∧ _) ↔ (memberAt z (coordinate 0 w) ∧ _)
  constructor
  · rintro ⟨hm,he,powerEq⟩
    have pos := (power_pos (2:M) (coordinate 0 w) (by norm_num)).trans_eq powerEq.symm
    have small := (BoundedDeductionTable.coordinate_le_log pos (0:M)).trans (log_monotone hw)
    exact ⟨(matchRows _ small).mpr ⟨he,hm⟩,powerEq⟩
  · rintro ⟨hm,powerEq⟩
    have pos := (power_pos (2:M) (coordinate 0 w) (by norm_num)).trans_eq powerEq.symm
    have small := (BoundedDeductionTable.coordinate_le_log pos (0:M)).trans (log_monotone hw)
    have eq := (matchRows _ small).mp hm
    exact ⟨eq.2,eq.1,powerEq⟩

/-- The two rule parameters may name different objects, provided each
row through the specified cutoff agrees. -/
theorem table_at (R : 𝚺₀.Semisentence 3) {A z h w : M}
    (rowsMatch : ∀ n≤h, ∀ C : M, R.val.Evalb ![A,n,C] ↔ deductionRule z {u | u∈C} n)
    (hw : w≤h) : (BoundedDeductionTable.test R).val.Evalb ![w,A] ↔ derives z w := by
  have testRows : (BoundedDeductionTable.test R).val.Evalb ![w,A] ↔
      ∃ C<2*(w+1), (∀ n≤log w, n∈C ↔ R.val.Evalb ![A,n,C]) ∧ R.val.Evalb ![A,w,C] := by
    simp [BoundedDeductionTable.test,FFL.FirstOrder.Arithmetic.lt_succ_iff_le,log_le_self]
  rw [testRows,BoundedDeductionTable.derives_iff_table z w]
  apply exists_congr
  intro C
  have bits : (∀ n≤log w, n∈C ↔ R.val.Evalb ![A,n,C]) ↔ BoundedDeductionTable.rows z (log w) C := by
    apply forall_congr'
    intro n
    apply forall_congr'
    intro hn
    rw [rowsMatch n (hn.trans ((log_le_self w).trans hw)) C]
  rw [bits,rowsMatch w hw C]

theorem fromSet_at (U : 𝚺₀.Semisentence 2) (B : 𝚺₀.Semisentence 3)
    (hu : ∀ w s : M, U.val.Evalb ![w,s] ↔ s=coordinate 1 w ∧ unaryNode w s)
    (hb : ∀ w s t : M, B.val.Evalb ![w,s,t] ↔ s=coordinate 1 w ∧ t=coordinate 2 w ∧ binaryNode w s t)
    {A z h w : M} (matchRows : agrees z A h) (hw : w≤h) :
    (fromSet U B).val.Evalb ![w,A] ↔ derives z w := by
  apply table_at _ (h := h) _ hw
  intro n hn C
  simp [BoundedDeductionTable.oneStep,deductionRule,leaf_at matchRows hn,hu,hb]

end Models
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedValidity
