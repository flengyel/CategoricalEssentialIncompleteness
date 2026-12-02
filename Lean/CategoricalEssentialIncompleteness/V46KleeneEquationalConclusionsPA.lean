/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationalOutputPA

/-! # Reading all three forms of equational conclusion inside PA

The initial, unary and binary forms of Df12 share the first coordinate,
which is the concluded equation. The two remaining coordinates may be
arbitrary internal numbers. Df15 reads the right-hand numeral of this
equation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.Arithmetic

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory (U := 𝗜𝚺 1) inferInstance

private theorem cast_mod (a p : ℕ) (hp : 0<p) :
    (a:M) % (p:M) = ((a%p:ℕ):M) := by
  have h : (a:M) = ((a/p:ℕ):M)*(p:M) + ((a%p:ℕ):M) := by
    exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.div_add_mod a p).symm :
      a = a/p*p + a%p)
  have hr : ((a%p:ℕ):M) < (p:M) := by exact_mod_cast Nat.mod_lt a hp
  conv_lhs => rw [h,FFL.FirstOrder.Arithmetic.mod_mul_add_of_lt _ _ hr]

theorem dvd_natCast (a p : ℕ) (hp : 0<p) : (p:M) ∣ (a:M) ↔ p ∣ a := by
  rw [←FFL.FirstOrder.Arithmetic.mod_eq_zero_iff_dvd,cast_mod _ _ hp,Nat.dvd_iff_mod_eq_zero]
  exact_mod_cast Iff.rfl

private theorem remainder_standard (a : M) (p : ℕ) (hp : 0<p) :
    ∃ i : ℕ, i<p ∧ a % (p:M) = (i:M) := by
  let _ : M↓[ℒₒᵣ] ⊧* 𝗥₀ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  have hb : 0 < (p:M) := by exact_mod_cast hp
  have hl := FFL.FirstOrder.Arithmetic.mod_lt a hb
  obtain ⟨i,hi⟩ := FFL.FirstOrder.Arithmetic.lt_numeral_iff (x := a % (p:M)) (n := p) |>.mp
    (by simpa only [numeral_eq_natCast_app] using hl)
  exact ⟨i,i.isLt,by simpa only [numeral_eq_natCast_app] using hi⟩

theorem natPrime_cast (p : ℕ) (hp : p.Prime) : Prime (p:M) := by
  have hpM : 0 < (p:M) := by exact_mod_cast hp.pos
  have hp1 : 1 < (p:M) := by exact_mod_cast hp.one_lt
  refine ⟨ne_of_gt hpM, by simpa only [FFL.FirstOrder.Arithmetic.unit_iff_eq_one] using ne_of_gt hp1, ?_⟩
  intro a b hab
  obtain ⟨i,hi,hai⟩ := remainder_standard a p hp.pos
  obtain ⟨j,hj,hbj⟩ := remainder_standard b p hp.pos
  have hmod := FFL.FirstOrder.Arithmetic.mod_eq_zero_iff_dvd.mpr hab
  rw [FFL.FirstOrder.Arithmetic.mod_mul hpM,hai,hbj,←Nat.cast_mul,cast_mod _ _ hp.pos] at hmod
  have hnat : (i*j)%p = 0 := by exact_mod_cast hmod
  rcases hp.dvd_mul.mp (Nat.dvd_iff_mod_eq_zero.mpr hnat) with hd | hd
  · left
    have hi0 : i=0 := (Nat.mod_eq_of_lt hi).symm.trans (Nat.dvd_iff_mod_eq_zero.mp hd)
    exact FFL.FirstOrder.Arithmetic.mod_eq_zero_iff_dvd.mp (by simpa [hi0] using hai)
  · right
    have hj0 : j=0 := (Nat.mod_eq_of_lt hj).symm.trans (Nat.dvd_iff_mod_eq_zero.mp hd)
    exact FFL.FirstOrder.Arithmetic.mod_eq_zero_iff_dvd.mp (by simpa [hj0] using hbj)

theorem not_dvd_power (p b n : M) (hp : Prime p) (hb : ¬p∣b) : ¬p∣power b n := by
  induction n using ISigma1.sigma1_succ_induction
  · let H : 𝚺₁.Semiformula M 3 := powerGraph.rew Rew.emb
    let D : 𝚺₀.Semiformula M 2 := dvd.rew Rew.emb
    exact ⟨.mkSigma “n. ∃ h, !H.val h n &b ∧ ¬!D.val &p h”, by intro v; simp [H,D]⟩
  case zero => simpa using hp.not_dvd_one
  case succ n ih =>
    rw [power_succ]
    exact fun h => (hp.dvd_mul.mp h).elim ih hb

/-- The first coordinate of a one-, two- or three-field tuple. The second
and third coordinates can be zero, which suppresses these factors. -/
def deductionNumber (c s t : M) : M := power 2 c * (power 3 s * power 5 t)

def equationNumber (l r : M) : M := power 2 15 * power 3 l * power 5 r

theorem read_conclusion (l n s t y : M) :
    rawOutputGraph.val.Evalb ![deductionNumber (equationNumber l (numeralValue n)) s t,y] ↔ y=n := by
  have h2 : Prime (2:M) := natPrime_cast 2 (by decide)
  have h5 : Prime (5:M) := natPrime_cast 5 (by decide)
  have h23 : ¬(2:M) ∣ 3 := fun h => (by decide : ¬(2:ℕ) ∣ 3) ((dvd_natCast 3 2 (by decide)).mp h)
  have h25 : ¬(2:M) ∣ 5 := fun h => (by decide : ¬(2:ℕ) ∣ 5) ((dvd_natCast 5 2 (by decide)).mp h)
  have h52 : ¬(5:M) ∣ 2 := fun h => (by decide : ¬(5:ℕ) ∣ 2) ((dvd_natCast 2 5 (by decide)).mp h)
  have h53 : ¬(5:M) ∣ 3 := fun h => (by decide : ¬(5:ℕ) ∣ 3) ((dvd_natCast 3 5 (by decide)).mp h)
  let c := equationNumber l (numeralValue n)
  let q := deductionNumber c s t
  have hc : exponentGraph.val.Evalb ![c,2,q] := by
    apply (exponentGraph_eval _ _ _).mpr
    right
    refine ⟨mul_pos (power_pos 2 _ (by norm_num))
      (mul_pos (power_pos 3 _ (by norm_num)) (power_pos 5 _ (by norm_num))),_,rfl,?_⟩
    exact fun h => (h2.dvd_mul.mp h).elim (not_dvd_power 2 3 s h2 h23) (not_dvd_power 2 5 t h2 h25)
  have hr : exponentGraph.val.Evalb ![numeralValue n,5,c] := by
    apply (exponentGraph_eval _ _ _).mpr
    right
    refine ⟨mul_pos (mul_pos (power_pos 2 _ (by norm_num)) (power_pos 3 _ (by norm_num)))
      (power_pos 5 _ (by norm_num)), power 2 15 * power 3 l, mul_comm .., ?_⟩
    exact fun h => (h5.dvd_mul.mp h).elim (not_dvd_power 5 2 15 h5 h52) (not_dvd_power 5 3 l h5 h53)
  have hn : rawOutputGraph.val.Evalb ![q,n] := by
    have he : rawOutputGraph.val.Evalb ![q,n] ↔ ∃ a b : M,
        exponentGraph.val.Evalb ![a,2,q] ∧ exponentGraph.val.Evalb ![b,5,a] ∧
        inverseGraph.val.Evalb ![n,b] := by simp [rawOutputGraph,numeral_eq_natCast_app]
    exact he.mpr ⟨c,numeralValue n,hc,hr,(inverse_numeral n n).mpr rfl⟩
  refine ⟨fun h => (output_existsUnique q).unique h hn, ?_⟩
  rintro rfl
  exact hn

end Models

def conclusionGraph : 𝚺₁.Semisentence 5 :=
  .mkSigma “q l n s t. ∃ r a b d c u v w,
    !numeralGraph.val r n ∧ !powerGraph.val a 15 2 ∧ !powerGraph.val b l 3 ∧
    !powerGraph.val d r 5 ∧ c=a*b*d ∧ !powerGraph.val u c 2 ∧ !powerGraph.val v s 3 ∧
    !powerGraph.val w t 5 ∧ q=u*(v*w)”

def conclusionLaw : ArithmeticSentence :=
  “∀ l n s t, (∃! q, !conclusionGraph.val q l n s t) ∧
    ∀ q y, !conclusionGraph.val q l n s t → (!rawOutputGraph.val q y ↔ y=n)”

theorem conclusions_PA : 𝗣𝗔 ⊢ conclusionLaw := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have he (q l n s t : M) : conclusionGraph.val.Evalb ![q,l,n,s,t] ↔
      q = deductionNumber (equationNumber l (numeralValue n)) s t := by
    simp [conclusionGraph,deductionNumber,equationNumber,numeral_eq_natCast_app]
  simp [models_iff,conclusionLaw,Matrix.comp_vecCons'',he]
  rintro l n s t _ y rfl
  exact read_conclusion l n s t y

end CategoricalEssentialIncompleteness.V46.KleeneEquational.Arithmetic
