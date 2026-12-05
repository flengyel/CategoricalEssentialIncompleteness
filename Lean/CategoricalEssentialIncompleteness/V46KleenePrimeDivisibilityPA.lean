/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneSystemCoordinatesPA
import Mathlib.Tactic.Ring

/-! # Prime divisibility at arbitrary internal indices

The arithmetic prime test says that a number larger than one has only
itself and one as divisors. In a model of PA, least-number induction on
positive linear combinations with signed coefficients gives Euclid's lemma.
This identifies the prime test used in Kleene's coordinate enumeration
with multiplicative primality.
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
local instance primeDivisibilitySigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance primeDivisibilityOpenInduction : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory (U := 𝗜𝚺 1) inferInstance
local instance primeDivisibilityPeanoMinus : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance

private def linearCombination (p a d : M) : Prop :=
  ∃ u v x y : M, d + (p*u+a*v) = p*x+a*y

private theorem linear_left (p a : M) : linearCombination p a p :=
  ⟨0,0,1,0,by simp⟩

private theorem linear_right (p a : M) : linearCombination p a a :=
  ⟨0,0,0,1,by simp⟩

private theorem linear_mul {p a d : M} (h : linearCombination p a d) (k : M) :
    linearCombination p a (d*k) := by
  obtain ⟨u,v,x,y,h⟩ := h
  refine ⟨u*k,v*k,x*k,y*k,?_⟩
  calc
    d*k + (p*(u*k)+a*(v*k)) = (d+(p*u+a*v))*k := by ring
    _ = (p*x+a*y)*k := congrArg (·*k) h
    _ = p*(x*k)+a*(y*k) := by ring

private theorem linear_difference {p a d s r : M} (hd : linearCombination p a d)
    (hs : linearCombination p a s) (he : s+r=d) : linearCombination p a r := by
  obtain ⟨u,v,x,y,hd⟩ := hd
  obtain ⟨j,k,f,g,hs⟩ := hs
  refine ⟨u+f,v+g,x+j,y+k,?_⟩
  calc
    r + (p*(u+f)+a*(v+g)) = r+(p*u+a*v)+(p*f+a*g) := by ring
    _ = r+(p*u+a*v)+(s+(p*j+a*k)) := by rw [hs]
    _ = ((s+r)+(p*u+a*v))+(p*j+a*k) := by ac_rfl
    _ = (p*x+a*y)+(p*j+a*k) := by rw [he,hd]
    _ = p*(x+j)+a*(y+k) := by ring

private theorem linear_gcd (p a : M) (hp : 0<p) :
    ∃ g : M, 0<g ∧ linearCombination p a g ∧ g∣p ∧ g∣a := by
  have hdef : 𝚺₁-Predicate (fun d : M => 0<d ∧ linearCombination p a d) :=
    ⟨.mkSigma “d. 0<d ∧ ∃ u v x y, d + (&p * u + &a * v) = &p * x + &a * y”,by intro w; simp [linearCombination]⟩
  obtain ⟨g,⟨hg,hlin⟩,hmin⟩ := InductionOnHierarchy.least_number 𝚺 1 hdef (x := p) ⟨hp,linear_left p a⟩
  have factor (d : M) (hd : linearCombination p a d) : g∣d := by
    apply FFL.FirstOrder.Arithmetic.mod_eq_zero_iff_dvd.mp
    by_contra h
    have hr := linear_difference hd (linear_mul hlin (d/g)) (FFL.FirstOrder.Arithmetic.div_add_mod d g)
    exact hmin (d%g) (FFL.FirstOrder.Arithmetic.mod_lt d hg) ⟨pos_iff_ne_zero.mpr h,hr⟩
  exact ⟨g,hg,hlin,factor p (linear_left p a),factor a (linear_right p a)⟩

theorem prime_of_isPrime {p : M} (hp : IsPrime p) : Prime p := by
  have hp0 : 0<p := _root_.zero_lt_one.trans hp.1
  refine ⟨hp0.ne',by simpa only [FFL.FirstOrder.Arithmetic.unit_iff_eq_one] using hp.1.ne',?_⟩
  intro a b hab
  by_cases h : p∣a
  · exact Or.inl h
  · right
    obtain ⟨g,_,hlin,hgp,hga⟩ := linear_gcd p a hp0
    rcases hp.2 g (FFL.FirstOrder.Arithmetic.le_of_dvd hp0 hgp) hgp with hg | hg
    · rw [hg] at hlin
      obtain ⟨u,v,x,y,he⟩ := hlin
      have hd (i j : M) : p ∣ p*(i*b)+(a*b)*j :=
        dvd_add (dvd_mul_right _ _) (Dvd.dvd.mul_right hab j)
      have hb : b + (p*(u*b)+(a*b)*v) = p*(x*b)+(a*b)*y := by
        calc
          b + (p*(u*b)+(a*b)*v) = (1+(p*u+a*v))*b := by ring
          _ = (p*x+a*y)*b := congrArg (·*b) he
          _ = p*(x*b)+(a*b)*y := by ring
      have hsum : p ∣ b+(p*(u*b)+(a*b)*v) := by rw [hb]; exact hd x y
      have hz := FFL.FirstOrder.Arithmetic.mod_eq_zero_iff_dvd.mpr hsum
      rw [FFL.FirstOrder.Arithmetic.mod_add_remove_right_of_dvd (hd u v) hp0] at hz
      exact FFL.FirstOrder.Arithmetic.mod_eq_zero_iff_dvd.mp hz
    · exact (h (hg ▸ hga)).elim

theorem primeAt_prime (i : M) : Prime (primeAt i) := prime_of_isPrime (primeAt_isPrime i)

theorem primeAt_lt_succ (i : M) : primeAt i < primeAt (i+1) := by
  rw [prime_succ]
  exact ((next_iff _ _).mp ((nextGraph_eval _ _).mpr rfl)).2.1

theorem primeAt_strictMono : StrictMono (primeAt : M → M) := by
  intro i j hij
  have h : ∀ k : M, i<k → primeAt i<primeAt k := by
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · let Q : 𝚺₁.Semiformula M 2 := primeGraph.rew Rew.emb
      exact ⟨.mkSigma “k. &i<k → ∃ p q, !Q.val p &i ∧ !Q.val q k ∧ p<q”,by intro v; simp [Q]⟩
    case zero => simp
    case succ k ih =>
      intro hk
      rcases lt_or_eq_of_le (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp hk) with hk | rfl
      · exact (ih hk).trans (primeAt_lt_succ k)
      · exact primeAt_lt_succ _
  exact h j hij

theorem lt_primeAt (i : M) : i < primeAt i := by
  induction i using ISigma1.sigma1_succ_induction
  · let Q : 𝚺₁.Semiformula M 2 := primeGraph.rew Rew.emb
    exact ⟨.mkSigma “i. ∃ p, !Q.val p i ∧ i<p”,by intro v; simp [Q]⟩
  case zero => rw [prime_zero]; norm_num
  case succ i ih => exact (FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr ih).trans_lt (primeAt_lt_succ i)

private theorem not_dvd_other_prime {i j : M} (h : i≠j) : ¬primeAt i ∣ primeAt j := by
  intro hd
  have hp := primeAt_isPrime j
  have hpos : 0<primeAt j := _root_.zero_lt_one.trans hp.1
  rcases hp.2 _ (FFL.FirstOrder.Arithmetic.le_of_dvd hpos hd) hd with h1 | he
  · exact (primeAt_isPrime i).1.ne' h1
  · exact h (primeAt_strictMono.injective he)

theorem coordinate_prime_power (i j c : M) :
    coordinate i (power (primeAt j) c) = if i=j then c else 0 := by
  classical
  let d := power (primeAt j) c
  have hd : 0<d := power_pos _ _ (_root_.zero_lt_one.trans (primeAt_isPrime j).1)
  apply (exponent_existsUnique (primeAt i) d (primeAt_isPrime i).1).unique (coordinate_spec _ _)
  apply (exponentGraph_eval _ _ _).mpr
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl]
    exact .inr ⟨hd,1,(mul_one _).symm,(primeAt_prime i).not_dvd_one⟩
  · rw [ite_eq_right h]
    exact .inr ⟨hd,d,by rw [power_zero,one_mul],
      not_dvd_power _ _ _ (primeAt_prime i) (not_dvd_other_prime h)⟩

theorem coordinate_mul (i : M) {a b : M} (ha : 0<a) (hb : 0<b) :
    coordinate i (a*b) = coordinate i a + coordinate i b := by
  obtain ⟨s,hs,hsd⟩ := ((exponentGraph_eval _ _ _).mp (coordinate_spec i a)).resolve_left
    (fun h => ha.ne' h.1) |>.2
  obtain ⟨t,ht,htd⟩ := ((exponentGraph_eval _ _ _).mp (coordinate_spec i b)).resolve_left
    (fun h => hb.ne' h.1) |>.2
  apply (exponent_existsUnique (primeAt i) (a*b) (primeAt_isPrime i).1).unique (coordinate_spec _ _)
  apply (exponentGraph_eval _ _ _).mpr
  refine .inr ⟨mul_pos ha hb,s*t,?_,fun h => ((primeAt_prime i).dvd_mul.mp h).elim hsd htd⟩
  rw [power_add]
  calc
    a*b = (power (primeAt i) (coordinate i a)*s)*(power (primeAt i) (coordinate i b)*t) :=
      congrArg₂ (·*·) hs ht
    _ = _ := by ac_rfl

theorem coordinate_index_lt {i d : M} (hd : 0<d) (hi : coordinate i d≠0) : i<d := by
  obtain ⟨a,ha⟩ := (FFL.FirstOrder.Arithmetic.zero_or_succ (coordinate i d)).resolve_left hi
  obtain ⟨s,hs,_⟩ := ((exponentGraph_eval _ _ _).mp (coordinate_spec i d)).resolve_left
    (fun h => hd.ne' h.1) |>.2
  rw [ha,power_succ] at hs
  have hdiv : primeAt i ∣ d :=
    ⟨power (primeAt i) a*s,hs.trans (by ac_rfl)⟩
  exact (lt_primeAt i).trans_le (FFL.FirstOrder.Arithmetic.le_of_dvd hd hdiv)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
