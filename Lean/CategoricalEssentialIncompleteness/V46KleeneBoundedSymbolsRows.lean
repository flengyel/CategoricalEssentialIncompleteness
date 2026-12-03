/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedPrimePower
public import CategoricalEssentialIncompleteness.V46KleeneBoundedSubstitutionPairs

/-! # Bounded tables for the iterated unary constructor

For a symbol with code `v` at index `i`, one set marks `v` and a second
marks `v+i`. The index is smaller than its code, and the next code is at
least twice the preceding code. Thus the second marks determine the
indices without collisions. The proper subexpressions of the symbol at
the root `z` have codes at most the binary logarithm of `z`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSymbols
open KleeneEquational.Arithmetic Rules

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem operand_log (t v : M) : v ≤ log (unaryApplicationNumber t v) := by
  simpa only [application_argument] using
    BoundedDeductionTable.coordinate_le_log (unaryApplicationNumber_pos t v) 1

private theorem next_lt (b t i : M) : symbolValue b t i < symbolValue b t (i+1) := by
  simpa only [symbolValue_succ, unaryApplicationNumber, application_argument] using
    (operand_log t (symbolValue b t i)).trans_lt (log_lt_self_of_pos (unaryApplicationNumber_pos _ _))

theorem symbol_mono (b t : M) : StrictMono (symbolValue b t) := by
  intro i j hij
  have h (j : M) : i<j → symbolValue b t i < symbolValue b t j := by
    induction j using ISigma1.sigma1_succ_induction
    · let S : 𝚺₁.Semiformula M 4 := symbolGraph.rew Rew.emb
      let v := symbolValue b t i
      refine ⟨.mkSigma “j. &i<j → ∃ w, !S.val w j &b &t ∧ &v<w”, ?_⟩
      intro a
      simp [S,v]
    case zero => simp
    case succ j ih =>
      intro ht
      rcases (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp ht).lt_or_eq with h' | rfl
      · exact (ih h').trans (next_lt b t j)
      · exact next_lt b t i
  exact h j hij

theorem index_lt {b : M} (hb : 0<b) (t i : M) : i < symbolValue b t i := by
  induction i using ISigma1.sigma1_succ_induction
  · let S : 𝚺₁.Semiformula M 4 := symbolGraph.rew Rew.emb
    exact ⟨.mkSigma “i. ∃ w, !S.val w i &b &t ∧ i<w”, by intro v; simp [S]⟩
  case zero => simpa using hb
  case succ i ih => exact (FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr ih).trans_lt (next_lt b t i)

private theorem separated (b t : M) {i j : M} (hij : i<j) :
    symbolValue b t i + symbolValue b t i ≤ symbolValue b t j := by
  let v := symbolValue b t i
  have h := operand_log t v
  have h' := (add_le_add h h).trans (BoundedSubstitution.twice_log_le _)
  have grow : v+v ≤ symbolValue b t (i+1) := by
    simpa only [symbolValue_succ,unaryApplicationNumber,v] using h'
  exact grow.trans ((symbol_mono b t).monotone (FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr hij))

private theorem locate {b t : M} (hb : 0<b) (k i j : M) (hi : i<symbolValue b t k)
    (h : symbolValue b t k+i = symbolValue b t j+j) : i=k := by
  rcases lt_trichotomy k j with lt | rfl | gt
  · have hm := (add_lt_add_right hi (symbolValue b t k)).trans_le (separated b t lt)
    exact ((hm.trans_le (show symbolValue b t j ≤ symbolValue b t j+j by simp)).ne h).elim
  · exact add_left_cancel h
  · have hm := (add_lt_add_right (index_lt hb t j) (symbolValue b t j)).trans_le (separated b t gt)
    exact ((hm.trans_le (show symbolValue b t k ≤ symbolValue b t k+i by simp)).ne h.symm).elim

def row (C D i v : M) : Prop := i<v ∧ v∈C ∧ v+i∈D

theorem snapshot {b : M} (hb : 0<b) (t l : M) :
    ∃ C < Exp.exp (l+l+1), ∃ D < Exp.exp (l+l+1),
      ∀ v≤l, ∀ i<v, (row C D i v ↔ v=symbolValue b t i) := by
  let S : 𝚺₁.Semiformula M 4 := symbolGraph.rew Rew.emb
  have hC : 𝚺₁-Predicate (fun v : M => ∃ j, v=symbolValue b t j) :=
    ⟨.mkSigma “v. ∃ j, !S.val v j &b &t”,by intro a; simp [S]⟩
  have hD : 𝚺₁-Predicate (fun a : M => ∃ j, a=symbolValue b t j+j) :=
    ⟨.mkSigma “a. ∃ j v, !S.val v j &b &t ∧ a=v+j”,by intro v; simp [S]⟩
  obtain ⟨C,cl,cm⟩ := finset_comprehension₁ hC (l+l+1)
  obtain ⟨D,dl,dm⟩ := finset_comprehension₁ hD (l+l+1)
  refine ⟨C,cl,D,dl,?_⟩
  intro v hv i hi
  have vl : v < l+l+1 := (hv.trans (show l≤l+l by simp)).trans_lt (lt_add_one _)
  have vi : v+i < l+l+1 := (add_le_add hv (hi.le.trans hv)).trans_lt (lt_add_one _)
  constructor
  · rintro ⟨_,hc,hd⟩
    obtain ⟨k,rfl⟩ := (cm v vl).mp hc
    obtain ⟨j,hj⟩ := (dm _ vi).mp hd
    rw [locate hb k i j hi hj]
  · intro he
    exact ⟨hi,(cm v vl).mpr ⟨i,he⟩,(dm _ vi).mpr ⟨i,congrArg (·+i) he⟩⟩

theorem limit (z : M) : Exp.exp (log z+log z+1) ≤ 2*((z+1)*(z+1)) := by
  have h : Exp.exp (log z) ≤ z+1 := by
    by_cases hz : z=0
    · simp [hz]
    · exact (exp_log_le_self (pos_iff_ne_zero.mpr hz)).trans (by simp)
  rw [exp_succ,exp_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h h (by simp) (by simp)) (by norm_num)

end Models
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSymbols
