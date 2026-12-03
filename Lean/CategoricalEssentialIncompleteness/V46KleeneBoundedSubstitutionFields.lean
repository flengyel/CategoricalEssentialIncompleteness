/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedSubstitutionComparison

/-! # Synchronized prime coordinates in Kleene's Df7

The arguments in the source and result occupy the same prime divisors.
Comparing these primes makes it possible to express the agreement of the
two heads and the selection of the same argument by bounded formulas.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSubstitution
open KleeneEquational.Arithmetic

def supportTest : 𝚺₀.Semisentence 2 := .mkSigma
  “a b. (∀ p<a+1, !isPrime.val p → !dvd.val p a → !dvd.val p b) ∧
    ∀ p<b+1, !isPrime.val p → !dvd.val p b → !dvd.val p a”

def headerTest (V : 𝚺₀.Semisentence 3) : 𝚺₀.Semisentence 2 := .mkSigma
  “a b. 0<a ∧ 0<b ∧ !supportTest.val a b ∧ ∃ k<a, !V.val k 2 a ∧ !V.val k 2 b”

def fieldTest (V : 𝚺₀.Semisentence 3) : 𝚺₀.Semisentence 4 := .mkSigma
  “a b u v. ∃ p<a+1, !isPrime.val p ∧ 2<p ∧ !dvd.val p a ∧ !V.val u p a ∧ !V.val v p b”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance substitutionFieldSigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

def valuationLaw (V : 𝚺₀.Semisentence 3) (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Prop :=
  ∀ i n k : M, V.val.Evalb ![k,primeAt i,n] ↔ k=coordinate i n

def header (a b : M) : Prop := 0<a ∧ 0<b ∧
  (∀ i : M, coordinate i a≠0 ↔ coordinate i b≠0) ∧ coordinate 0 a=coordinate 0 b

def field (a b u v : M) : Prop :=
  ∃ i : M, i≠0 ∧ coordinate i a≠0 ∧ u=coordinate i a ∧ v=coordinate i b

theorem prime_dvd_iff_coordinate (i : M) {a : M} (ha : 0<a) :
    primeAt i ∣ a ↔ coordinate i a≠0 := by
  have zero : coordinate i a=0 ↔ ¬primeAt i ∣ a := by
    constructor
    · intro h
      have sp := coordinate_spec i a
      rw [h] at sp
      obtain ⟨s,hs,hsd⟩ := ((exponentGraph_eval _ _ _).mp sp).resolve_left (fun h => ha.ne' h.1) |>.2
      rw [power_zero,one_mul] at hs
      simpa only [hs] using hsd
    · intro hd
      apply (exponent_existsUnique (primeAt i) a (primeAt_isPrime i).1).unique (coordinate_spec i a)
      exact (exponentGraph_eval _ _ _).mpr (.inr ⟨ha,a,by simp,hd⟩)
  exact ⟨fun hd h0 => zero.mp h0 hd,fun hn => Classical.byContradiction fun hd => hn (zero.mpr hd)⟩

private theorem support_eval {a b : M} (ha : 0<a) (hb : 0<b) :
    supportTest.val.Evalb ![a,b] ↔ ∀ i : M, coordinate i a≠0 ↔ coordinate i b≠0 := by
  have cut (c d : M) (hc : 0<c) :
      (∀ p≤c, IsPrime p → p∣c → p∣d) ↔ ∀ p : M, IsPrime p → p∣c → p∣d :=
    ⟨fun h p hp hd => h p (FFL.FirstOrder.Arithmetic.le_of_dvd hc hd) hp hd,
     fun h p _ hp hd => h p hp hd⟩
  have he : supportTest.val.Evalb ![a,b] ↔
      (∀ p : M, IsPrime p → p∣a → p∣b) ∧ (∀ p : M, IsPrime p → p∣b → p∣a) := by
    simp [supportTest,FFL.FirstOrder.Arithmetic.lt_succ_iff_le,cut a b ha,cut b a hb]
  rw [he]
  constructor
  · rintro ⟨h,k⟩ i
    rw [← prime_dvd_iff_coordinate i ha,← prime_dvd_iff_coordinate i hb]
    exact ⟨h _ (primeAt_isPrime i),k _ (primeAt_isPrime i)⟩
  · intro h
    constructor
    · intro p hp hd
      obtain ⟨i,rfl⟩ := primeAt_covers hp
      exact (prime_dvd_iff_coordinate i hb).mpr ((h i).mp ((prime_dvd_iff_coordinate i ha).mp hd))
    · intro p hp hd
      obtain ⟨i,rfl⟩ := primeAt_covers hp
      exact (prime_dvd_iff_coordinate i ha).mpr ((h i).mpr ((prime_dvd_iff_coordinate i hb).mp hd))

theorem header_eval (V : 𝚺₀.Semisentence 3) (hV : valuationLaw V M) (a b : M) :
    (headerTest V).val.Evalb ![a,b] ↔ header a b := by
  have hcode (n k : M) : V.val.Evalb ![k,2,n] ↔ k=coordinate 0 n := by
    simpa only [prime_zero] using hV 0 n k
  by_cases ha : 0<a
  · by_cases hb : 0<b
    · simp [headerTest,header,ha,hb,support_eval ha hb,hcode]
      intro _
      exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ coordinate_lt ha 0, h.symm⟩⟩
    · simp [headerTest,header,hb]
  · simp [headerTest,header,ha]

theorem field_eval (V : 𝚺₀.Semisentence 3) (hV : valuationLaw V M) {a : M} (ha : 0<a) (b u v : M) :
    (fieldTest V).val.Evalb ![a,b,u,v] ↔ field a b u v := by
  have hf : (fieldTest V).val.Evalb ![a,b,u,v] ↔
      ∃ p≤a, IsPrime p ∧ 2<p ∧ p∣a ∧ V.val.Evalb ![u,p,a] ∧ V.val.Evalb ![v,p,b] := by
    simp [fieldTest,FFL.FirstOrder.Arithmetic.lt_succ_iff_le]
  rw [hf]
  constructor
  · rintro ⟨p,_,hp,h2,hd,hu,hv⟩
    obtain ⟨i,rfl⟩ := primeAt_covers hp
    have hi : i≠0 := fun eq => (ne_of_lt h2) (by rw [eq,prime_zero])
    exact ⟨i,hi,(prime_dvd_iff_coordinate i ha).mp hd,(hV i a u).mp hu,(hV i b v).mp hv⟩
  · rintro ⟨i,hi,hd,rfl,rfl⟩
    have hp := (prime_dvd_iff_coordinate i ha).mpr hd
    have h2 := primeAt_strictMono (pos_iff_ne_zero.mpr hi)
    rw [prime_zero] at h2
    exact ⟨primeAt i,FFL.FirstOrder.Arithmetic.le_of_dvd ha hp,primeAt_isPrime i,h2,hp,
      (hV i a _).mpr rfl,(hV i b _).mpr rfl⟩

theorem support_of_tuple {a : M} (hc : primeProduct a (length a)=a) (i : M) :
    coordinate i a≠0 ↔ i<length a := by
  refine ⟨fun h => ?_,coordinate_ne_zero_of_tuple hc⟩
  by_contra hn
  exact h ((congrArg (coordinate i) hc.symm).trans ((coordinate_primeProduct i a _).trans (ite_eq_right hn)))

theorem header_of_substitution {a b x t : M} (hc : compoundInput a) (hx : a≠x)
    (hna : ¬(a=21 ∨ letter 25 a)) (h : substitutes b a t x) : header a b := by
  rcases h with ⟨ht,_,_,rfl⟩
  have ha := (prefix_pos a _).trans_eq hc.2.2.1
  have hh := pos_iff_ne_zero.mpr (coordinate_ne_zero_of_tuple hc.2.2.1 hc.2.1)
  obtain ⟨canon,len,head,_⟩ := substitutionValue_fields x t a ht ha hc.2.1 hh hx hna
  refine ⟨ha,substitutionValue_pos x t a (term_pos ht),?_,head.symm⟩
  intro i
  rw [support_of_tuple hc.2.2.1,support_of_tuple canon,len]

theorem length_of_header {a b : M} (hc : compoundInput a) (hh : header a b) : length b=length a :=
  length_of_support hh.2.1 (fun i => (hh.2.2.1 i).symm.trans (support_of_tuple hc.2.2.1 i))

end Models
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSubstitution
