/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedDeductionTable

/-! # Two bounded sets for a descent through a pair of Kleene expressions

For a positive pair `(a,b)`, mark `a+b` in the first set and `a+b+a`
in the second. The second mark belongs to the interval from `a+b` to
`2*(a+b)`. Along a simultaneous descent the intervals are disjoint.
This allows a bounded formula to recover both operands on a path.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSubstitution

def markedTest : 𝚺₀.Semisentence 4 := .mkSigma
  “a b S T. 0<a ∧ 0<b ∧ a+b∈S ∧ (a+b)+a∈T”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance substitutionPairSigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

def marked (S T a b : M) : Prop := 0<a ∧ 0<b ∧ a+b∈S ∧ (a+b)+a∈T

@[simp] theorem marked_eval (a b S T : M) :
    markedTest.val.Evalb ![a,b,S,T] ↔ marked S T a b := by
  simp [markedTest,marked]

theorem marked_empty (a b : M) : ¬marked 0 0 a b := by simp [marked]

private theorem self_le_add (a b : M) : a ≤ a+b := by
  simpa only [add_zero] using add_le_add (le_refl a) (show (0:M) ≤ b by simp)

theorem marked_mono {S T S' T' a b : M}
    (hS : ∀ i ∈ S, i ∈ S') (hT : ∀ j ∈ T, j ∈ T') :
    marked S T a b → marked S' T' a b := fun h =>
  ⟨h.1,h.2.1,hS _ h.2.2.1,hT _ h.2.2.2⟩

/-- Inserting a pair above all previous intervals adds precisely that pair. -/
theorem marked_insert {S T u v : M} (hu : 0<u) (hv : 0<v)
    (hS : ∀ i ∈ S, i+i ≤ u+v) (hT : ∀ j ∈ T, j < u+v) (a b : M) :
    marked (insert (u+v) S) (insert ((u+v)+u) T) a b ↔
      (a=u ∧ b=v) ∨ marked S T a b := by
  constructor
  · rintro ⟨ha,hb,hs,ht⟩
    rcases mem_bitInsert_iff.mp hs with hit | old
    · rcases mem_bitInsert_iff.mp ht with same | below
      · rw [hit] at same
        have haf : a=u := add_left_cancel same
        rw [haf] at hit
        exact .inl ⟨haf,add_left_cancel hit⟩
      · exact (not_lt_of_ge (hit.symm.le.trans (self_le_add _ _)) (hT _ below)).elim
    · rcases mem_bitInsert_iff.mp ht with same | below
      · have ha' : a < a+b := lt_add_of_pos_right _ hb
        have hlt : (a+b)+a < u+v :=
          (add_lt_add_of_le_of_lt (le_refl (a+b)) ha').trans_le (hS _ old)
        rw [same] at hlt
        exact (not_lt_of_ge (self_le_add _ _) hlt).elim
      · exact .inr ⟨ha,hb,old,below⟩
  · rintro (⟨rfl,rfl⟩ | h)
    · exact ⟨hu,hv,mem_bitInsert_iff.mpr (.inl rfl),mem_bitInsert_iff.mpr (.inl rfl)⟩
    · exact marked_mono (fun _ hi => mem_bitInsert_iff.mpr (.inr hi))
        (fun _ hi => mem_bitInsert_iff.mpr (.inr hi)) h

/-- These bounds leave an unused interval for the next pair on the path. -/
def short (S T a b : M) : Prop :=
  (∀ i ∈ S, i ≤ log a+log b) ∧ (∀ j ∈ T, j < (log a+log b)+(log a+log b))

theorem short_empty (a b : M) : short 0 0 a b := by simp [short]

theorem twice_log_le (a : M) : log a+log a ≤ a := by
  have hexp (i : M) : i+i ≤ Exp.exp i := by
    induction i using ISigma1.sigma1_succ_induction
    · let E : 𝚺₀.Semiformula M 2 := expDef.rew Rew.emb
      refine ⟨.mkSigma “i. ∃ e, !E.val e i ∧ i+i≤e”,?_⟩
      intro v
      simp [E]
    case zero => simp
    case succ i ih =>
      by_cases hi : i=0
      · simp [hi,one_add_one_eq_two]
      · have hone := FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp (pos_iff_ne_zero.mpr hi)
        have two : (1:M)+1 ≤ Exp.exp i := (add_le_add hone hone).trans ih
        simpa only [exp_succ,two_mul,add_assoc,add_left_comm,add_comm] using add_le_add ih two
  by_cases ha : a=0
  · simp [ha]
  · exact (hexp _).trans (exp_log_le_self (pos_iff_ne_zero.mpr ha))

theorem intervals_below {S T a b : M} (h : short S T a b) :
    (∀ i ∈ S, i+i ≤ a+b) ∧ (∀ j ∈ T, j < a+b) := by
  have top : (log a+log b)+(log a+log b) ≤ a+b := by
    simpa only [add_assoc,add_left_comm,add_comm] using add_le_add (twice_log_le a) (twice_log_le b)
  exact ⟨fun i hi => (add_le_add (h.1 i hi) (h.1 i hi)).trans top,
    fun j hj => (h.2 j hj).trans_le top⟩

theorem short_insert {S T u v a b : M} (h : short S T u v) (hv : 0<v)
    (hu' : u ≤ log a) (hv' : v ≤ log b) :
    short (insert (u+v) S) (insert ((u+v)+u) T) a b := by
  have top := add_le_add hu' hv'
  have old := intervals_below h
  constructor
  · intro i hi
    rcases mem_bitInsert_iff.mp hi with rfl | hm
    · exact top
    · exact ((self_le_add i i).trans (old.1 i hm)).trans top
  · intro j hj
    rcases mem_bitInsert_iff.mp hj with rfl | hm
    · exact (add_lt_add_of_le_of_lt (le_refl (u+v)) (lt_add_of_pos_right u hv)).trans_le
        (add_le_add top top)
    · exact ((old.2 j hm).trans_le top).trans_le (self_le_add _ _)

/-- The two set codes are strictly less than `2 × (a × b + 1)²` for positive expression codes `a` and `b`. -/
theorem masks_bound {S T a b : M} (h : short S T a b) (ha : 0<a) (hb : 0<b) :
    S < (a*b+1)*(a*b+1)*2 ∧ T < (a*b+1)*(a*b+1)*2 := by
  let l := log a+log b
  have leprod : Exp.exp l ≤ a*b := by
    rw [show l=log a+log b from rfl,exp_add]
    exact mul_le_mul (exp_log_le_self ha) (exp_log_le_self hb) (by simp) (by simp)
  have plus : Exp.exp l ≤ a*b+1 := leprod.trans (by simp)
  have size : Exp.exp ((l+l)+1) ≤ (a*b+1)*(a*b+1)*2 := by
    rw [exp_succ,exp_add,mul_comm (2:M)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul plus plus (by simp) (by simp)) (by norm_num)
  constructor
  · apply lt_of_lt_of_le _ size
    apply lt_exp_iff.mpr
    intro i hi
    exact ((h.1 i hi).trans (self_le_add l l)).trans_lt (lt_add_one _)
  · apply lt_of_lt_of_le _ size
    exact lt_exp_iff.mpr (fun j hj => (h.2 j hj).trans (lt_add_one _))

end Models
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSubstitution
