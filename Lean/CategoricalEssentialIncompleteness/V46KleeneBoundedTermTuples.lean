/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedSubstitutionFields
public import CategoricalEssentialIncompleteness.V46KleeneBoundedPrimePower

/-! # Initial segments of prime divisors in Kleene's sequence coding

A positive number is the product of its first length-many prime powers
when its prime divisors form an initial segment. The largest divisor in
this segment identifies the final entry of a nonempty sequence.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedTerm
open BoundedSubstitution (prime_dvd_iff_coordinate support_of_tuple)

def canonicalTest : 𝚺₀.Semisentence 1 := .mkSigma
  “z. 0<z ∧ ∀ p<z+1, !isPrime.val p → !dvd.val p z →
    ∀ q<p, !isPrime.val q → !dvd.val q z”

def finalPrimeTest : 𝚺₀.Semisentence 2 := .mkSigma
  “p z. 0<z ∧ !isPrime.val p ∧ !dvd.val p z ∧
    ∀ q<z+1, !isPrime.val q → !dvd.val q z → q≤p”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance boundedTupleSigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

def initialSupport (z : M) : Prop :=
  ∀ i j : M, j<i → coordinate i z≠0 → coordinate j z≠0

theorem canonical_iff_support (z : M) :
    primeProduct z (length z)=z ↔ 0<z ∧ initialSupport z := by
  constructor
  · intro canon
    exact ⟨(prefix_pos z _).trans_eq canon,fun i j hi hd =>
      (support_of_tuple canon j).mpr (hi.trans ((support_of_tuple canon i).mp hd))⟩
  · rintro ⟨hz,closed⟩
    have last : coordinate z z=0 := Classical.byContradiction fun h =>
      _root_.lt_irrefl z (coordinate_index_lt hz h)
    let A : 𝚺₁.Semiformula M 3 := componentGraph.rew Rew.emb
    have d : 𝚺₁-Predicate (fun i : M => coordinate i z=0) :=
      ⟨.mkSigma “i. !A.val 0 i &z”,by intro v; simp [A,eq_comm]⟩
    obtain ⟨k,hk,below⟩ := InductionOnHierarchy.least_number 𝚺 1 d (x := z) last
    have hs (i : M) : coordinate i z≠0 ↔ i<k := by
      refine ⟨fun hi => ?_,below i⟩
      by_contra hn
      rcases (le_of_not_gt hn).lt_or_eq with hlt | he
      · exact closed i k hlt hi hk
      · exact hi (he ▸ hk)
    have len := length_of_support hz hs
    apply primeProduct_full hz
    intro i hi
    exact (hs i).mpr (hi.trans_eq len)

theorem canonical_eval (z : M) :
    canonicalTest.val.Evalb ![z] ↔ primeProduct z (length z)=z := by
  rw [canonical_iff_support]
  have raw : canonicalTest.val.Evalb ![z] ↔
      0<z ∧ ∀ p≤z, IsPrime p → p∣z → ∀ q<p, IsPrime q → q∣z := by
    simp [canonicalTest,FFL.FirstOrder.Arithmetic.lt_succ_iff_le]
  rw [raw]
  constructor
  · rintro ⟨hz,h⟩
    refine ⟨hz,?_⟩
    intro i j hj hd
    have hp := (prime_dvd_iff_coordinate i hz).mpr hd
    exact (prime_dvd_iff_coordinate j hz).mp
      (h _ (FFL.FirstOrder.Arithmetic.le_of_dvd hz hp) (primeAt_isPrime i) hp
        _ (primeAt_strictMono hj) (primeAt_isPrime j))
  · rintro ⟨hz,h⟩
    refine ⟨hz,?_⟩
    intro p _ hp hd q hq hqp
    obtain ⟨i,rfl⟩ := primeAt_covers hp
    obtain ⟨j,rfl⟩ := primeAt_covers hqp
    exact (prime_dvd_iff_coordinate j hz).mpr
      (h i j (primeAt_strictMono.lt_iff_lt.mp hq) ((prime_dvd_iff_coordinate i hz).mp hd))

theorem finalPrime_eval (p z : M) : finalPrimeTest.val.Evalb ![p,z] ↔
    0<z ∧ IsPrime p ∧ p∣z ∧ ∀ q : M, IsPrime q → q∣z → q≤p := by
  have raw : finalPrimeTest.val.Evalb ![p,z] ↔
      0<z ∧ IsPrime p ∧ p∣z ∧ ∀ q≤z, IsPrime q → q∣z → q≤p := by
    simp [finalPrimeTest,FFL.FirstOrder.Arithmetic.lt_succ_iff_le]
  rw [raw]
  constructor
  · rintro ⟨hz,hp,hd,h⟩
    exact ⟨hz,hp,hd,fun q hq hqd => h q (FFL.FirstOrder.Arithmetic.le_of_dvd hz hqd) hq hqd⟩
  · rintro ⟨hz,hp,hd,h⟩
    exact ⟨hz,hp,hd,fun q _ hq hdq => h q hq hdq⟩

theorem finalPrime_at {z : M} (canon : primeProduct z (length z)=z) (i : M) :
    finalPrimeTest.val.Evalb ![primeAt i,z] ↔ i+1=length z := by
  have hz := (prefix_pos z _).trans_eq canon
  have present (j : M) : primeAt j ∣ z ↔ j<length z :=
    (prime_dvd_iff_coordinate j hz).trans (support_of_tuple canon j)
  rw [finalPrime_eval]
  constructor
  · rintro ⟨_,_,hi,largest⟩
    apply le_antisymm (FFL.FirstOrder.Arithmetic.succ_le_iff_lt.mpr ((present i).mp hi))
    apply le_of_not_gt
    intro lt
    exact (not_le_of_gt (primeAt_lt_succ i))
      (largest _ (primeAt_isPrime (i+1)) ((present _).mpr lt))
  · intro tail
    refine ⟨hz,primeAt_isPrime i,(present i).mpr ((lt_add_one i).trans_eq tail),?_⟩
    intro p hp hd
    obtain ⟨j,rfl⟩ := primeAt_covers hp
    have hj := (present j).mp hd
    rw [←tail] at hj
    exact primeAt_strictMono.monotone (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp hj)

end Models
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedTerm
