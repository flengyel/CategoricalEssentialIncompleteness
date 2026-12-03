/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedPrimePowerRows

/-! # Polynomial bounds for the two binary exponentiation tables

For base `b > 1`, a row with value `y` and modulus `i` satisfies
`b*y ≤ i ≤ y⁴`. Squaring the modulus preserves these bounds both for
the even and for the odd successor of a binary prefix. Each table is
less than `i²`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedPrimePower
open KleeneEquational.Arithmetic

def certificateFormula : 𝚺₁.Semisentence 3 := .mkSigma
  “b a y. ∃ k i A B, !tableFormula.val b k i A B ∧
    !extDef.val a i A ∧ !extDef.val y i B ∧
    b*y≤i ∧ i≤(y*y)*(y*y) ∧ A<i*i ∧ B<i*i”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

def certificate (b a y : M) : Prop :=
  ∃ k i A B : M, table b k i A B ∧ ext i A=a ∧ ext i B=y ∧
    b*y≤i ∧ i≤(y^2)^2 ∧ A<i^2 ∧ B<i^2

@[simp] theorem certificateFormula_eval (b a y : M) :
    certificateFormula.val.Evalb ![b,a,y] ↔ certificate b a y := by
  simp [certificateFormula, certificate, sq, eq_comm, Matrix.comp_vecCons'']

private theorem modulus_exists (n : M) : 2≤n → ∃ k ≤ n^2, n≤k ∧ PPow2 k := by
  induction n using ISigma1.sigma1_succ_induction
  · let P : 𝚺₀.Semiformula M 1 := ppow2Def.rew Rew.emb
    refine ⟨.mkSigma “n. 2≤n → ∃ k <⁺ n*n, n≤k ∧ !P.val k”, ?_⟩
    intro v
    simp [P,sq]
  case zero => simp
  case succ n ih =>
    intro h
    by_cases hn : 2≤n
    · obtain ⟨k,hk,hlo,hp⟩ := ih hn
      rcases hlo.eq_or_lt with rfl | hlt
      · exact ⟨n^2, FFL.FirstOrder.Arithmetic.sq_le_sq.mpr (by simp),
          FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr
            (lt_square_of_lt (FFL.FirstOrder.Arithmetic.one_lt_iff_two_le.mpr hn)), hp.sq⟩
      · exact ⟨k, hk.trans (FFL.FirstOrder.Arithmetic.sq_le_sq.mpr (by simp)),
          FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr hlt, hp⟩
    · have hle := FFL.FirstOrder.Arithmetic.lt_two_iff_le_one.mp (lt_of_not_ge hn)
      rcases FFL.FirstOrder.Arithmetic.le_one_iff_eq_zero_or_one.mp hle with rfl | rfl
      · norm_num at h
      · exact ⟨2, by norm_num, by norm_num, PPow2.two⟩

private theorem first_row {b : M} (hb : 1<b) : certificate b 1 b := by
  obtain ⟨k, hk, hbk, hp⟩ := modulus_exists b (FFL.FirstOrder.Arithmetic.one_lt_iff_two_le.mp hb)
  let i := k^2
  have bs : b^2 ≤ i := FFL.FirstOrder.Arithmetic.sq_le_sq.mpr hbk
  have bi : b<i := (lt_square_of_lt hb).trans_le bs
  have oi : (1:M)<i := hb.trans bi
  let A := Exponential.append i 0 1
  let B := Exponential.append i 0 b
  have hA : ext i A=1 := Exponential.ext_append_last _ _ oi
  have hB : ext i B=b := Exponential.ext_append_last _ _ bi
  exact ⟨i,i,A,B,⟨hp.sq,hp.sq,le_rfl,hA,hB,fun u hu h => (hu.not_ge h.1).elim⟩,
    hA,hB,by simpa [sq] using bs, FFL.FirstOrder.Arithmetic.sq_le_sq.mpr hk,
    Exponential.append_lt _ _ oi,Exponential.append_lt _ _ bi⟩

private theorem extend_row {b a y c w : M} (hb : 1<b) (hy : 0<y) (h : certificate b a y)
    (hd : (c=2*a ∧ w=y^2) ∨ (c=2*a+1 ∧ w=y^2*b)) : certificate b c w := by
  obtain ⟨k,i,A,B,hT,hA,hB,hlo,hhi,_,_⟩ := h
  have hal : a<i := by rw [←hA]; exact ext_lt A hT.2.1.pos
  have hc : c<i^2 := by
    have hodd := (two_mul_add_one_lt_two_mul_of_lt hal).trans_le (two_mul_le_sq hT.2.1.two_le)
    rcases hd with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (lt_add_one _).trans hodd
    · exact hodd
  have hl : b*w≤i^2 := by
    apply le_trans _ (FFL.FirstOrder.Arithmetic.sq_le_sq.mpr hlo)
    rcases hd with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · simpa only [mul_pow] using
        mul_le_mul_of_nonneg_right (FFL.FirstOrder.Arithmetic.le_sq b) (show 0≤y^2 by simp)
    · exact le_of_eq (by simp only [sq, mul_left_comm, mul_comm])
  have hw : 0<w := by
    rcases hd with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact pow_pos hy 2
    · exact mul_pos (pow_pos hy 2) (_root_.zero_lt_one.trans hb)
  have hw' : w<i^2 := (lt_mul_of_pos_of_one_lt_left hw hb).trans_le hl
  have hyw : y^2≤w := by
    rcases hd with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact le_rfl
    · exact le_mul_of_one_le_right (by simp) hb.le
  have bound : i^2 ≤ (w^2)^2 :=
    (FFL.FirstOrder.Arithmetic.sq_le_sq.mpr hhi).trans
      (FFL.FirstOrder.Arithmetic.sq_le_sq.mpr (FFL.FirstOrder.Arithmetic.sq_le_sq.mpr hyw))
  refine ⟨k,i^2,Exponential.append (i^2) A c,Exponential.append (i^2) B w,
    append_row hT hc hw' (by simpa only [hA,hB] using hd),
    Exponential.ext_append_last _ _ hc,Exponential.ext_append_last _ _ hw',hl,bound,
    Exponential.append_lt _ _ hc,Exponential.append_lt _ _ hw'⟩

theorem power_certificate (b a : M) (hb : 1<b) : 0<a → certificate b a (power b a) := by
  induction a using sigma1_polynomial_induction
  · let P : 𝚺₁.Semiformula M 3 := powerGraph.rew Rew.emb
    let C : 𝚺₁.Semiformula M 3 := certificateFormula.rew Rew.emb
    refine ⟨.mkSigma “a. 0<a → ∃ y, !P.val y a &b ∧ !C.val &b a y”, ?_⟩
    intro v
    simp [P,C]
  case zero => simp
  case even a ha ih =>
    intro _
    rw [power_double]
    exact extend_row hb (power_pos _ _ (_root_.zero_lt_one.trans hb)) (ih ha) (.inl ⟨rfl,rfl⟩)
  case odd a ih =>
    intro _
    by_cases ha : a=0
    · have h1 : power b (1:M) = b := by
        simpa only [zero_add,power_zero,one_mul] using power_succ b 0
      simpa [ha,h1] using first_row hb
    · rw [power_succ, power_double]
      exact extend_row hb (power_pos _ _ (_root_.zero_lt_one.trans hb))
        (ih (pos_iff_ne_zero.mpr ha)) (.inr ⟨rfl,rfl⟩)

end Models
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedPrimePower
