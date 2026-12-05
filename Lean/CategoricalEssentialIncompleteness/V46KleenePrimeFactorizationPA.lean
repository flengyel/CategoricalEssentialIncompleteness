/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrimeDivisibilityPA

/-! # Recovering an internally long tuple from its prime coordinates

Every prime in a PA model occurs in its ordered enumeration. The product of
an initial segment of the prime powers of a positive number divides that
number. The quotient is one when all prime coordinates outside the segment
vanish. Together with Kleene's count of nonzero coordinates, this recovers
a positive tuple whose initial coordinates are all nonzero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped Classical

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance primeFactorizationSigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance primeFactorizationPeanoMinus : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem primeAt_covers {p : M} (hp : IsPrime p) : ∃ i : M, primeAt i=p := by
  let Q : 𝚺₁.Semiformula M 2 := primeGraph.rew Rew.emb
  have hdef : 𝚺₁-Predicate (fun i : M => p≤primeAt i) :=
    ⟨.mkSigma “i. ∃ q, !Q.val q i ∧ &p≤q”,by intro v; simp [Q]⟩
  obtain ⟨j,hj,hmin⟩ := InductionOnHierarchy.least_number 𝚺 1 hdef (x := p) (lt_primeAt p).le
  refine ⟨j,?_⟩
  rcases FFL.FirstOrder.Arithmetic.zero_or_succ j with rfl | ⟨i,rfl⟩
  · rw [prime_zero] at hj ⊢
    exact le_antisymm (by
      simpa only [one_add_one_eq_two] using FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr hp.1) hj
  · have hi : primeAt i<p := lt_of_not_ge (hmin i (lt_add_one i))
    rcases hj.lt_or_eq with h | he
    · rw [prime_succ] at h
      have hn := ((next_iff _ _).mp ((nextGraph_eval (nextPrime (primeAt i)) (primeAt i)).mpr rfl)).2.2
      exact (hn p h hi hp).elim
    · exact he.symm

theorem coordinate_one (i : M) : coordinate i 1=0 := by
  have h := coordinate_prime_power i i (0:M)
  rw [power_zero,ite_eq_left (rfl : i=i)] at h
  exact h

theorem coordinate_at_zero (i : M) : coordinate i 0=0 := by
  apply (exponent_existsUnique (primeAt i) 0 (primeAt_isPrime i).1).unique (coordinate_spec _ _)
  exact (exponentGraph_eval _ _ _).mpr (.inl ⟨rfl,rfl⟩)

theorem coordinate_self_prime (i : M) : coordinate i (primeAt i)=1 := by
  have hp : power (primeAt i) (1:M)=primeAt i := by
    simpa only [zero_add,power_zero,one_mul] using power_succ (primeAt i) (0:M)
  have h := coordinate_prime_power i i (1:M)
  rw [hp,ite_eq_left (rfl : i=i)] at h
  exact h

theorem prefix_pos (z k : M) : 0<primeProduct z k := by
  induction k using ISigma1.sigma1_succ_induction
  · let P : 𝚺₁.Semiformula M 3 := prefixGraph.rew Rew.emb
    exact ⟨.mkSigma “k. ∃ p, !P.val p k &z ∧ 0<p”,by intro v; simp [P]⟩
  case zero => rw [prefix_zero]; exact _root_.zero_lt_one
  case succ k ih =>
    rw [prefix_succ]
    exact mul_pos ih (power_pos _ _ (_root_.zero_lt_one.trans (primeAt_isPrime _).1))

theorem coordinate_primeProduct (i z k : M) :
    coordinate i (primeProduct z k)=if i<k then coordinate i z else 0 := by
  induction k using ISigma1.sigma1_succ_induction
  · let P : 𝚺₁.Semiformula M 3 := prefixGraph.rew Rew.emb
    let A : 𝚺₁.Semiformula M 3 := componentGraph.rew Rew.emb
    let y := coordinate i z
    refine ⟨.mkSigma “k. ∃ v a, !P.val v k &z ∧ !A.val a &i v ∧
      ((&i<k ∧ a=&y) ∨ (k≤&i ∧ a=0))”,?_⟩
    intro v
    by_cases h : i<v 0
    · simp [P,A,y,h,not_le_of_gt h]
    · simp [P,A,y,h,le_of_not_gt h]
  case zero => simp [coordinate_one]
  case succ k ih =>
    rw [prefix_succ,coordinate_mul i (prefix_pos z k)
      (power_pos _ _ (_root_.zero_lt_one.trans (primeAt_isPrime _).1)),ih,coordinate_prime_power]
    rcases lt_trichotomy i k with h | rfl | h
    · have hs := h.trans (lt_add_one k)
      simp only [ite_eq_left h,ite_eq_left hs,ite_eq_right h.ne,add_zero]
    · simp
    · have hs : ¬i<k+1 := fun he => h.not_ge (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp he)
      simp only [ite_eq_right h.not_gt,ite_eq_right h.ne',ite_eq_right hs,zero_add]

theorem prefix_dvd (z k : M) (hz : 0<z) : primeProduct z k ∣ z := by
  induction k using ISigma1.sigma1_succ_induction
  · let P : 𝚺₁.Semiformula M 3 := prefixGraph.rew Rew.emb
    let D : 𝚺₀.Semiformula M 2 := dvd.rew Rew.emb
    exact ⟨.mkSigma “k. ∃ v, !P.val v k &z ∧ !D.val v &z”,by intro v; simp [P,D]⟩
  case zero => simp
  case succ k ih =>
    obtain ⟨s,he⟩ := ih
    have hs : 0<s := pos_iff_ne_zero.mpr fun h => hz.ne' (by simpa [h] using he)
    have hc : coordinate k z=coordinate k s := by
      calc
        coordinate k z = coordinate k (primeProduct z k * s) := congrArg (coordinate k) he
        _ = coordinate k s := by
          rw [coordinate_mul k (prefix_pos z k) hs,coordinate_primeProduct,
            ite_eq_right (_root_.lt_irrefl _),zero_add]
    obtain ⟨r,hr,_⟩ := ((exponentGraph_eval _ _ _).mp (coordinate_spec k s)).resolve_left
      (fun h => hs.ne' h.1) |>.2
    rw [prefix_succ]
    refine ⟨r,?_⟩
    calc
      z = primeProduct z k * s := he
      _ = primeProduct z k * (power (primeAt k) (coordinate k s)*r) := congrArg (primeProduct z k * ·) hr
      _ = _ := by rw [hc,mul_assoc]

theorem eq_one_of_zero_coordinates {s : M} (hs : 0<s) (hz : ∀ i : M, coordinate i s=0) : s=1 := by
  by_contra h
  have hgt := lt_of_le_of_ne (FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp hs) (Ne.symm h)
  obtain ⟨p,hp,hd⟩ := prime_divisor s hgt
  obtain ⟨i,hp'⟩ := primeAt_covers hp
  obtain ⟨r,hr⟩ := hd
  have hrpos : 0<r := pos_iff_ne_zero.mpr fun h => hs.ne' (by simpa [h] using hr)
  have hc : 0<coordinate i s := by
    calc
      0 < (1:M)+coordinate i r := by positivity
      _ = coordinate i s := by
        calc
          (1:M)+coordinate i r = coordinate i (primeAt i*r) := by
            rw [coordinate_mul i (_root_.zero_lt_one.trans (primeAt_isPrime _).1) hrpos,coordinate_self_prime]
          _ = coordinate i s := congrArg (coordinate i) (by rw [hp',←hr])
  exact hc.ne' (hz i)

theorem primeProduct_of_zero_tail {z l : M} (hz : 0<z) (ht : ∀ i : M, l≤i → coordinate i z=0) :
    primeProduct z l=z := by
  obtain ⟨s,he⟩ := prefix_dvd z l hz
  have hs : 0<s := pos_iff_ne_zero.mpr fun h => hz.ne' (by simpa [h] using he)
  have hzero (i : M) : coordinate i s=0 := by
    have h := (congrArg (coordinate i) he).trans (coordinate_mul i (prefix_pos z l) hs)
    rw [coordinate_primeProduct] at h
    by_cases hi : i<l
    · rw [ite_eq_left hi] at h
      exact add_left_cancel (show coordinate i z+coordinate i s=coordinate i z+0 by
        simpa only [add_zero] using h.symm)
    · rw [ite_eq_right hi,zero_add] at h
      exact h.symm.trans (ht i (le_of_not_gt hi))
  have h1 := eq_one_of_zero_coordinates hs hzero
  simpa only [h1,mul_one] using he.symm

theorem count_monotone (z : M) : Monotone (count z) := by
  intro i j hij
  have h : ∀ k : M, i≤k → count z i≤count z k := by
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · let C : 𝚺₁.Semiformula M 3 := countGraph.rew Rew.emb
      exact ⟨.mkSigma “k. &i≤k → ∃ a b, !C.val a &i &z ∧ !C.val b k &z ∧ a≤b”,by intro v; simp [C]⟩
    case zero =>
      intro hi
      have hi0 := le_antisymm hi (FFL.FirstOrder.Arithmetic.zero_le _)
      rw [hi0]
    case succ k ih =>
      intro hk
      rcases hk.lt_or_eq with hl | rfl
      · apply (ih (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp hl)).trans
        rw [count_succ z k]
        split
        · exact le_refl _
        · exact (lt_add_one _).le
      · exact le_refl _
  exact h j hij

theorem count_full {z l : M} (h : ∀ i<l, coordinate i z≠0) : count z l=l := by
  have hh : ∀ k : M, k≤l → count z k=k := by
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · let C : 𝚺₁.Semiformula M 3 := countGraph.rew Rew.emb
      exact ⟨.mkSigma “k. k≤&l → !C.val k k &z”,by intro v; simp [C,eq_comm]⟩
    case zero => simp
    case succ k ih =>
      intro hk
      have hl := FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mp hk
      rw [count_succ,ite_eq_right (h k hl),ih hl.le]
  exact hh l (le_refl _)

theorem primeProduct_full {z : M} (hz : 0<z) (h : ∀ i<length z, coordinate i z≠0) :
    primeProduct z (length z)=z := by
  apply primeProduct_of_zero_tail hz
  intro i hi
  by_contra hn
  have hi' : i<z := coordinate_index_lt hz hn
  have h1 : length z≤count z i := (count_full h).symm.le.trans (count_monotone z hi)
  have h2 := count_monotone z (FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr hi')
  rw [count_succ,ite_eq_right hn] at h2
  exact (not_lt_of_ge h2) (h1.trans_lt (lt_add_one _))

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
