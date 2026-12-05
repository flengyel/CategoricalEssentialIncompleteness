/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneNumeralsPA

/-! # Kleene's two projections of a deduction in PA

Section 45, function 19, takes the exponent of the indicated prime and
assigns exponent zero to the number zero. In §56 Df15 only the primes
two and five occur. We give the two projections and the inverse numeral
their arithmetic definitions at arbitrary arguments of a PA model.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.Arithmetic

def exponentGraph : 𝚺₁.Semisentence 3 :=
  .mkSigma “a b n. (n = 0 ∧ a = 0) ∨
    (0 < n ∧ ∃ h m, !powerGraph.val h a b ∧ n = h*m ∧ ¬b ∣ m)”

def rawOutputGraph : 𝚺₁.Semisentence 2 :=
  .mkSigma “q y. ∃ c r, !exponentGraph.val c 2 q ∧ !exponentGraph.val r 5 c ∧ !inverseGraph.val y r”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory (U := 𝗜𝚺 1) inferInstance

theorem power_add (b n k : M) : power b (n+k) = power b n * power b k := by
  induction k using ISigma1.sigma1_succ_induction
  · let H : 𝚺₁.Semiformula M 3 := powerGraph.rew Rew.emb
    exact ⟨.mkSigma “k. ∃ r s t, !H.val r (&n+k) &b ∧ !H.val s &n &b ∧ !H.val t k &b ∧ r=s*t”,
      by intro v; simp [H]⟩
  case zero => simp
  case succ k ih => simp only [←add_assoc, power_succ, ih, mul_assoc]

theorem exponentGraph_eval (a b n : M) : exponentGraph.val.Evalb ![a,b,n] ↔
    (n=0 ∧ a=0) ∨ (0<n ∧ ∃ m, n=power b a*m ∧ ¬b∣m) := by simp [exponentGraph]

private theorem factor_exists (b n : M) (hb : 1 < b) (hn : 0 < n) :
    ∃ a m, n=power b a*m ∧ ¬ b∣m := by
  have h : ∀ z : M, 0<z → ∃ a m, z=power b a*m ∧ ¬b∣m := by
    intro z
    induction z using ISigma1.sigma1_order_induction
    · let H : 𝚺₁.Semiformula M 3 := powerGraph.rew Rew.emb
      let D : 𝚺₀.Semiformula M 2 := dvd.rew Rew.emb
      exact ⟨.mkSigma “z. 0 < z → ∃ a m p, !H.val p a &b ∧ z=p*m ∧ ¬!D.val &b m”,
        by intro v; simp [H,D]⟩
    case ind z ih =>
      intro hz
      by_cases hdiv : b ∣ z
      · obtain ⟨t, ht⟩ := hdiv
        have ht0 : 0 < t := pos_iff_ne_zero.mpr fun he => (ne_of_gt hz) (by simp [ht,he])
        have htz : t < z := by rw [ht]; exact lt_mul_of_one_lt_left ht0 hb
        obtain ⟨a,m,ha,hm⟩ := ih t htz ht0
        exact ⟨a+1,m, by rw [ht,ha,power_succ]; ac_rfl, hm⟩
      · exact ⟨0,z,by simp,hdiv⟩
  exact h n hn

private theorem exponent_order_impossible {b a c s t : M} (hb : 1<b) (hac : a<c)
    (h : power b a*s = power b c*t) (hs : ¬b∣s) : False := by
  obtain ⟨k,hk⟩ := exists_add_of_le (FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr hac)
  have h1 : power b (1:M) = b := by simpa only [zero_add,power_zero,one_mul] using power_succ b (0:M)
  have he : power b a*s = power b a*(b*(power b k*t)) := by
    simpa only [hk,power_add,h1,mul_assoc] using h
  exact hs ⟨power b k*t,mul_left_cancel₀ (ne_of_gt (power_pos b a (by positivity))) he⟩

theorem exponent_existsUnique (b n : M) (hb : 1<b) : ∃! a, exponentGraph.val.Evalb ![a,b,n] := by
  by_cases hzero : n = 0
  · subst n
    simp [exponentGraph_eval]
  have hn := pos_iff_ne_zero.mpr hzero
  obtain ⟨a,m,ha,hm⟩ := factor_exists b n hb hn
  refine ⟨a,(exponentGraph_eval _ _ _).mpr (.inr ⟨hn,m,ha,hm⟩),?_⟩
  intro c hc
  obtain ⟨t,ht,hbt⟩ := ((exponentGraph_eval _ _ _).mp hc).resolve_left (fun h => hzero h.1) |>.2
  rcases lt_trichotomy c a with h | h | h
  · exact (exponent_order_impossible hb h (ht.symm.trans ha) hbt).elim
  · exact h
  · exact (exponent_order_impossible hb h (ha.symm.trans ht) hm).elim

theorem output_existsUnique (q : M) : ∃! y, rawOutputGraph.val.Evalb ![q,y] := by
  obtain ⟨c,hc,uc⟩ := exponent_existsUnique (2:M) q (by norm_num)
  obtain ⟨r,hr,ur⟩ := exponent_existsUnique (5:M) c (by norm_num)
  obtain ⟨y,hy,uy⟩ := inverse_existsUnique r
  have he (v : M) : rawOutputGraph.val.Evalb ![q,v] ↔
      ∃ a b : M, exponentGraph.val.Evalb ![a,2,q] ∧ exponentGraph.val.Evalb ![b,5,a] ∧
        inverseGraph.val.Evalb ![v,b] := by simp [rawOutputGraph,numeral_eq_natCast_app]
  refine ⟨y,(he y).mpr ⟨c,r,hc,hr,hy⟩,?_⟩
  intro v hv
  obtain ⟨a,b,ha,hb,hv⟩ := (he v).mp hv
  obtain rfl := uc a ha
  obtain rfl := ur b hb
  exact uy v hv

end Models

theorem exponent_nat (n p a : ℕ) (hp : Nat.Prime p) :
    exponentGraph.val.Evalb ![a,p,n] ↔ a = n.factorization p := by
  by_cases hz : n = 0
  · simp [hz,exponentGraph_eval]
  obtain ⟨k,hk,uk⟩ := exponent_existsUnique p n hp.one_lt
  obtain ⟨s,hs,hn⟩ := ((exponentGraph_eval _ _ _).mp hk).resolve_left (fun h => hz h.1) |>.2
  rw [power_nat] at hs
  have hs0 : s ≠ 0 := fun h => hz (by simp [hs,h])
  have hk' : n.factorization p = k := by
    rw [hs,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hs0]
    simp [hp.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hn]
  rw [hk']
  exact ⟨fun h => uk a h, fun h => h ▸ hk⟩

theorem inverse_nat (y c : ℕ) : inverseGraph.val.Evalb ![y,c] ↔ y = inverseNumeral c := by
  by_cases h : isNumeral c
  · obtain ⟨n,_,rfl⟩ := h
    rw [inverseNumeral_numeral,←numeralValue_nat]
    exact inverse_numeral n y
  · have hn : ∀ n, numeralValue n ≠ c := fun n he =>
      h ⟨n, by rw [←he,numeralValue_nat]; exact indexedSymbol_lower _ _ _, (numeralValue_nat n).symm.trans he⟩
    have hy : c ≠ numeralValue y := (hn y).symm
    simp [inverseGraph_eval,inverseNumeral_default c h,hn,hy]

theorem output_nat (q y : ℕ) : rawOutputGraph.val.Evalb ![q,y] ↔ y = rawOutput q := by
  have h2 : Nat.Prime 2 := by decide
  have h5 : Nat.Prime 5 := by decide
  simp [rawOutputGraph,exponent_nat _ 2 _ h2,exponent_nat _ 5 _ h5,
    numeral_eq_natCast_app,inverse_nat,rawOutput, component]

def readoutTotal : ArithmeticSentence := “∀ q, ∃! y, !rawOutputGraph.val q y”

theorem readout_PA : 𝗣𝗔 ⊢ readoutTotal := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,readoutTotal,output_existsUnique]

end CategoricalEssentialIncompleteness.V46.KleeneEquational.Arithmetic
