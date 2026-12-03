/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedTermRules
public import CategoricalEssentialIncompleteness.V46KleeneBoundedSymbols

/-! # Quantification over the fields of a Kleene tuple

A canonical tuple has exactly an initial segment of prime divisors.
Testing the exponents at the occupied primes gives the universal and
existential field tests for Df6. The largest divisor among its primes
selects the last field of a nonempty tuple.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedRules
open KleeneEquational.Arithmetic

def allFields (Q : 𝚺₀.Semisentence 1) : 𝚺₀.Semisentence 2 :=
  let V := BoundedPrimePower.valuation
  .mkSigma “s z. ∀ p <⁺ z, (s≤p ∧ !isPrime.val p ∧ p∣z) → ∃ c <⁺ z, !V.val c p z ∧ !Q.val c”

def hasField : 𝚺₀.Semisentence 2 :=
  let V := BoundedPrimePower.valuation
  .mkSigma “z c. ∃ p <⁺ z, !isPrime.val p ∧ p∣z ∧ !V.val c p z”

def lastField : 𝚺₀.Semisentence 2 :=
  let V := BoundedPrimePower.valuation
  let F := BoundedTerm.finalPrimeTest
  .mkSigma “c z. ∃ p <⁺ z, !F.val p z ∧ !V.val c p z”

def systemFormula (E : 𝚺₀.Semisentence 1) : 𝚺₀.Semisentence 1 :=
  let H := allFields E
  let C := BoundedTerm.canonicalTest
  .mkSigma “z. !C.val z ∧ 2∣z ∧ !H.val 0 z”

def memberFormula (E : 𝚺₀.Semisentence 1) : 𝚺₀.Semisentence 2 :=
  let S := systemFormula E
  .mkSigma “z c. !S.val z ∧ !hasField.val z c”

def numeralCodeFormula : 𝚺₀.Semisentence 1 :=
  let N := BoundedSymbols.numeralTest
  .mkSigma “c. ∃ i < c+1, !N.val c i”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem coordinate_bound (i z : M) : coordinate i z ≤ z := by
  by_cases hz : z=0
  · simp only [hz,coordinate_at_zero,le_refl]
  · exact (coordinate_lt (pos_iff_ne_zero.mpr hz) i).le

theorem occupied {z : M} (hc : primeProduct z (length z)=z) (i : M) :
    primeAt i ∣ z ↔ i<length z :=
  (BoundedSubstitution.prime_dvd_iff_coordinate i ((prefix_pos z _).trans_eq hc)).trans
    (BoundedSubstitution.support_of_tuple hc i)

theorem allFields_eval (Q : 𝚺₀.Semisentence 1) (s z : M) (hc : primeProduct z (length z)=z) :
    (allFields Q).val.Evalb ![s,z] ↔
      ∀ i<length z, s≤primeAt i → Q.val.Evalb ![coordinate i z] := by
  have hz := (prefix_pos z _).trans_eq hc
  have raw : (allFields Q).val.Evalb ![s,z] ↔
      ∀ p≤z, (s≤p ∧ IsPrime p ∧ p∣z) →
        ∃ c≤z, BoundedPrimePower.valuation.val.Evalb ![c,p,z] ∧ Q.val.Evalb ![c] := by
    simp [allFields]
  rw [raw]
  constructor
  · intro h i hi hs
    have hd := (occupied hc i).mpr hi
    obtain ⟨c,_,hv,hc'⟩ := h _ (FFL.FirstOrder.Arithmetic.le_of_dvd hz hd) ⟨hs,primeAt_isPrime i,hd⟩
    rwa [(BoundedPrimePower.prime_coordinate i c z).mp hv] at hc'
  · rintro h p _ ⟨hs,hp,hd⟩
    obtain ⟨i,rfl⟩ := primeAt_covers hp
    exact ⟨_,coordinate_bound i z,(BoundedPrimePower.prime_coordinate i _ z).mpr rfl,
      h i ((occupied hc i).mp hd) hs⟩

theorem hasField_eval (z c : M) (hc : primeProduct z (length z)=z) :
    hasField.val.Evalb ![z,c] ↔ ∃ i<length z, c=coordinate i z := by
  have hz := (prefix_pos z _).trans_eq hc
  have raw : hasField.val.Evalb ![z,c] ↔ ∃ p≤z, IsPrime p ∧ p∣z ∧
      BoundedPrimePower.valuation.val.Evalb ![c,p,z] := by
    simp [hasField]
  rw [raw]
  constructor
  · rintro ⟨p,_,hp,hd,hv⟩
    obtain ⟨i,rfl⟩ := primeAt_covers hp
    exact ⟨i,(occupied hc i).mp hd,(BoundedPrimePower.prime_coordinate i c z).mp hv⟩
  · rintro ⟨i,hi,rfl⟩
    have hd := (occupied hc i).mpr hi
    exact ⟨_,FFL.FirstOrder.Arithmetic.le_of_dvd hz hd,primeAt_isPrime i,hd,
      (BoundedPrimePower.prime_coordinate i _ z).mpr rfl⟩

theorem lastField_eval (z c : M) (hc : primeProduct z (length z)=z) (hl : 0<length z) :
    lastField.val.Evalb ![c,z] ↔ c=finalEquation z := by
  have hz := (prefix_pos z _).trans_eq hc
  obtain ⟨k,hk⟩ := (FFL.FirstOrder.Arithmetic.zero_or_succ (length z)).resolve_left hl.ne'
  have he : finalEquation z=coordinate k z := by rw [finalEquation,hk,FFL.FirstOrder.Arithmetic.add_sub_self]
  have raw : lastField.val.Evalb ![c,z] ↔ ∃ p≤z, BoundedTerm.finalPrimeTest.val.Evalb ![p,z] ∧
      BoundedPrimePower.valuation.val.Evalb ![c,p,z] := by
    simp [lastField]
  rw [raw,he]
  constructor
  · rintro ⟨p,_,hp,hv⟩
    obtain ⟨i,rfl⟩ := primeAt_covers ((BoundedTerm.finalPrime_eval p z).mp hp).2.1
    have hik : i=k := add_right_cancel (((BoundedTerm.finalPrime_at hc i).mp hp).trans hk)
    subst i
    exact (BoundedPrimePower.prime_coordinate k c z).mp hv
  · rintro rfl
    have hh := (BoundedTerm.finalPrime_at hc k).mpr hk.symm
    exact ⟨_,FFL.FirstOrder.Arithmetic.le_of_dvd hz ((BoundedTerm.finalPrime_eval _ z).mp hh).2.2.1,
      hh,(BoundedPrimePower.prime_coordinate k _ z).mpr rfl⟩

theorem system_eval (E : 𝚺₀.Semisentence 1) (hE : ∀ c : M, E.val.Evalb ![c] ↔ equationOK c) (z : M) :
    (systemFormula E).val.Evalb ![z] ↔ systemOK z := by
  by_cases hc : primeProduct z (length z)=z
  · simp [systemFormula,systemOK,BoundedTerm.canonical_eval,hc,BoundedTerm.two_divides hc,
      allFields_eval E 0 z hc,hE]
  · simp [systemFormula,systemOK,BoundedTerm.canonical_eval,hc]

theorem member_eval (E : 𝚺₀.Semisentence 1) (hE : ∀ c : M, E.val.Evalb ![c] ↔ equationOK c) (z c : M) :
    (memberFormula E).val.Evalb ![z,c] ↔ memberAt z c := by
  by_cases hs : systemOK z
  · simp [memberFormula,memberAt,system_eval E hE,hs,hasField_eval z c hs.1]
  · simp [memberFormula,memberAt,system_eval E hE,hs]

theorem numeralCode_eval (c : M) : numeralCodeFormula.val.Evalb ![c] ↔ numeralCode c := by
  simp [numeralCodeFormula,numeralCode,BoundedSymbols.numeral_eval]

end Models
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedRules
