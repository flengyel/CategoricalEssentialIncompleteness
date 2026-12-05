/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneInitialDeductionPA
public import Foundation.FirstOrder.Arithmetic.Exponential.Pow2

/-! # Kleene's singleton systems in models of PA

The only prime that can divide a power of two is two. Hence the list
recovered from two to a positive exponent has length one, and its last
coordinate is that exponent. Df6 and the initial clause of Df12 then
recognize the equation of a singleton system.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic

def singletonSentence (P : 𝚺₁.Semisentence 3) (B I : 𝚫₁.Semisentence 2)
    (E : 𝚫₁.Semisentence 1) : ArithmeticSentence :=
  “∀ c d z, !P.val z c 2 →
    ((!B.sigma.val z d ↔ (!E.sigma.val c ∧ d=c)) ∧
      ∀ w, !P.val w d 2 → (!I.sigma.val z w ↔ (!E.sigma.val c ∧ d=c)))”

def singletonLaws : ArithmeticSentence := singletonSentence powerGraph memberTest initialTest equationTest

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory (U := 𝗜𝚺 1) inferInstance

private theorem power_two_pow2 (c : M) : Pow2 (power 2 c) := by
  induction c using ISigma1.sigma1_succ_induction
  · let H : 𝚺₁.Semiformula M 3 := powerGraph.rew Rew.emb
    let D : 𝚺₀.Semiformula M 1 := pow2Def.rew Rew.emb
    exact ⟨.mkSigma “c. ∃ h, !H.val h c 2 ∧ !D.val h”,by intro v; simp [H,D]⟩
  case zero => simpa only [power_zero] using (pow2_one (V := M))
  case succ c ih =>
    rw [power_succ,mul_comm]
    exact pow2_mul_two.mpr ih

private theorem two_lt_prime_succ (i : M) : 2 < primeAt (i+1) := by
  have hi : (2:M) ≤ primeAt i := by
    simpa only [one_add_one_eq_two] using (FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr (primeAt_isPrime i).1)
  rw [prime_succ]
  exact hi.trans_lt ((next_iff _ _).mp ((nextGraph_eval _ _).mpr rfl)).2.1

theorem coordinate_succ_power (i c : M) : coordinate (i+1) (power 2 c) = 0 := by
  let p := primeAt (i+1)
  have hp : IsPrime p := primeAt_isPrime _
  have htwo : (2:M) < p := two_lt_prime_succ i
  have hn : Pow2 (power 2 c) := power_two_pow2 c
  have hnd : ¬p ∣ power 2 c := by
    intro hd
    have h2 := hn.dvd (FFL.FirstOrder.Arithmetic.le_of_dvd hn.pos hd) hp.1 hd
    rcases hp.2 2 htwo.le h2 with h | h
    · exact (by norm_num : (2:M) ≠ 1) h
    · exact htwo.ne h
  have h0 : exponentGraph.val.Evalb ![0,p,power 2 c] :=
    (exponentGraph_eval _ _ _).mpr (.inr ⟨hn.pos,power 2 c,by rw [power_zero,one_mul],hnd⟩)
  exact (exponent_existsUnique p (power 2 c) hp.1).unique (coordinate_spec _ _) h0

private theorem one_eq_count (z : M) (h0 : coordinate 0 z ≠ 0)
    (hs : ∀ i : M, coordinate (i+1) z = 0) (k : M) : 1 = count z (k+1) := by
  induction k using ISigma1.sigma1_succ_induction
  · let C : 𝚺₁.Semiformula M 3 := countGraph.rew Rew.emb
    exact ⟨.mkSigma “k. !C.val 1 (k+1) &z”,by intro v; simp [C]⟩
  case zero => rw [count_succ z 0,ite_eq_right h0,count_zero,zero_add]
  case succ k ih =>
    rw [count_succ z (k+1),hs k,ite_eq_left rfl]
    exact ih

theorem length_power {c : M} (hc : 0 < c) : length (power 2 c) = 1 := by
  have h0 : coordinate 0 (power 2 c) ≠ 0 := by rw [coordinate_zero_power]; exact hc.ne'
  obtain ⟨k,hk⟩ := (FFL.FirstOrder.Arithmetic.zero_or_succ (power 2 c)).resolve_left
    (power_pos 2 c (by norm_num)).ne'
  exact (congrArg (count (power 2 c)) hk).trans
    (one_eq_count (power 2 c) h0 (fun i => coordinate_succ_power i c) k).symm

theorem finalEquation_power {c : M} (hc : 0 < c) : finalEquation (power 2 c) = c := by
  rw [finalEquation,length_power hc,FFL.FirstOrder.Arithmetic.sub_self,coordinate_zero_power]

theorem equationOK_pos {c : M} (hc : equationOK c) : 0 < c := by
  have h := mul_pos (mul_pos (power_pos (2:M) 15 (by norm_num))
    (power_pos 3 (coordinate 1 c) (by norm_num))) (power_pos 5 (coordinate 2 c) (by norm_num))
  exact h.trans_eq hc.1

theorem systemOK_power {c : M} (hc : 0 < c) : systemOK (power 2 c) ↔ equationOK c := by
  have hl := length_power hc
  have hp : primeProduct (power 2 c) 1 = power 2 c := by
    simpa only [zero_add,prefix_zero,prime_zero,coordinate_zero_power,one_mul] using
      prefix_succ (power 2 c) (0:M)
  constructor
  · intro h
    have ha := h.2.2 0 (show 0 < length (power 2 c) by rw [hl]; exact _root_.zero_lt_one)
    exact (coordinate_zero_power c) ▸ ha
  · intro h
    refine ⟨by rw [hl]; exact hp,by rw [hl]; exact _root_.zero_lt_one,?_⟩
    intro i hi
    rw [hl] at hi
    rw [FFL.FirstOrder.Arithmetic.lt_one_iff_eq_zero.mp hi,coordinate_zero_power]
    exact h

theorem memberAt_power (c d : M) :
    memberAt (power 2 c) d ↔ equationOK c ∧ d = c := by
  by_cases hc : c=0
  · subst c
    have h0 : coordinate 0 (1:M) = 0 := by simpa only [power_zero] using coordinate_zero_power (0:M)
    have hl : length (1:M) = 0 := by
      have hh : count (1:M) (0+1)=0 := by rw [count_succ (1:M) 0,ite_eq_left h0,count_zero]
      simpa only [length,zero_add] using hh
    constructor
    · intro h
      have hp := h.1.2.1
      rw [power_zero,hl] at hp
      exact (_root_.lt_irrefl _ hp).elim
    · intro h
      exact (_root_.lt_irrefl _ (equationOK_pos h.1)).elim
  · have hp : 0<c := pos_iff_ne_zero.mpr hc
    have hl := length_power hp
    constructor
    · rintro ⟨h, i, hi, hd⟩
      rw [hl] at hi
      rw [FFL.FirstOrder.Arithmetic.lt_one_iff_eq_zero.mp hi,coordinate_zero_power] at hd
      exact ⟨(systemOK_power hp).mp h,hd⟩
    · intro h
      exact ⟨(systemOK_power hp).mpr h.1,0,by rw [hl]; exact _root_.zero_lt_one,h.2.trans (coordinate_zero_power c).symm⟩

theorem isInitial_singleton (c d : M) :
    isInitial (power 2 c) (power 2 d) ↔ equationOK c ∧ d = c :=
  (isInitial_power _ _).trans (memberAt_power c d)

private theorem singletonSentence_eval (P : 𝚺₁.Semisentence 3) (B I : 𝚫₁.Semisentence 2)
    (E : 𝚫₁.Semisentence 1)
    (hp : ∀ v c b : M, P.val.Evalb ![v,c,b] ↔ v=power b c)
    (hb : ∀ z d : M, B.sigma.val.Evalb ![z,d] ↔ memberAt z d)
    (hi : ∀ z w : M, I.sigma.val.Evalb ![z,w] ↔ isInitial z w)
    (he : ∀ c : M, E.sigma.val.Evalb ![c] ↔ equationOK c) :
    M↓[ℒₒᵣ] ⊧ singletonSentence P B I E := by
  simp [models_iff,singletonSentence,hp,hb,hi,he,memberAt_power,isInitial_singleton]

end Models

theorem singleton_PA : 𝗣𝗔 ⊢ singletonLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact singletonSentence_eval powerGraph memberTest initialTest equationTest
    (powerGraph_eval (M := M)) member_sigma initial_sigma equation_sigma

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
