/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedTermTuples

/-! # One bounded application of Kleene's term formation rules

The successor has exactly the two prime fields 2 and 3. In a function
application, every occupied prime after the head contributes an operand.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedTerm

def argumentTest : 𝚺₀.Semisentence 2 :=
  let V := BoundedPrimePower.valuation
  .mkSigma “z C. ∀ p<z+1, !isPrime.val p → 2<p → !dvd.val p z →
    ∃ u<z, !V.val u p z ∧ u∈C”

def successorRule : 𝚺₀.Semisentence 2 :=
  let V := BoundedPrimePower.valuation
  .mkSigma “z C. !finalPrimeTest.val 3 z ∧ !V.val 23 2 z ∧ ∃ a<z, !V.val a 3 z ∧ a∈C”

def functionRule (F : 𝚺₀.Semisentence 1) : 𝚺₀.Semisentence 2 :=
  let V := BoundedPrimePower.valuation
  .mkSigma “z C. !dvd.val 2 z ∧ (∃ h<z, !V.val h 2 z ∧ !F.val h) ∧ !argumentTest.val z C”

def rule (V F : 𝚺₀.Semisentence 1) : 𝚺₀.Semisentence 2 :=
  let A := functionRule F
  .mkSigma “z C. z=21 ∨ !V.val z ∨
    (!canonicalTest.val z ∧ (!successorRule.val z C ∨ !A.val z C))”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance boundedTermRulesSigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem val_two (a n : M) : BoundedPrimePower.valuation.val.Evalb ![a,2,n] ↔ a=coordinate 0 n := by
  simpa only [prime_zero] using BoundedPrimePower.prime_coordinate (0:M) a n

theorem val_three (a n : M) : BoundedPrimePower.valuation.val.Evalb ![a,3,n] ↔ a=coordinate 1 n := by
  simpa only [primeAt_one] using BoundedPrimePower.prime_coordinate (1:M) a n

theorem val_five (a n : M) : BoundedPrimePower.valuation.val.Evalb ![a,5,n] ↔ a=coordinate 2 n := by
  simpa only [primeAt_two] using BoundedPrimePower.prime_coordinate (2:M) a n

def arguments (z C : M) : Prop :=
  ∀ i<length z, i=0 ∨ (coordinate i z<z ∧ coordinate i z∈C)

theorem argument_eval {z : M} (canon : primeProduct z (length z)=z) (C : M) :
    argumentTest.val.Evalb ![z,C] ↔ arguments z C := by
  have hz := (prefix_pos z _).trans_eq canon
  have raw : argumentTest.val.Evalb ![z,C] ↔
      ∀ p≤z, IsPrime p → 2<p → p∣z →
        ∃ u<z, BoundedPrimePower.valuation.val.Evalb ![u,p,z] ∧ u∈C := by
    simp [argumentTest,FFL.FirstOrder.Arithmetic.lt_succ_iff_le]
  rw [raw]
  constructor
  · intro h i hi
    by_cases h0 : i=0
    · exact .inl h0
    · have hp := (BoundedSubstitution.prime_dvd_iff_coordinate i hz).mpr
          ((BoundedSubstitution.support_of_tuple canon i).mpr hi)
      have h2 := primeAt_strictMono (pos_iff_ne_zero.mpr h0)
      rw [prime_zero] at h2
      obtain ⟨u,hu,hv,hm⟩ := h (primeAt i) (FFL.FirstOrder.Arithmetic.le_of_dvd hz hp)
        (primeAt_isPrime i) h2 hp
      have eq := (BoundedPrimePower.prime_coordinate i u z).mp hv
      exact .inr ⟨eq ▸ hu,eq ▸ hm⟩
  · intro h p _ hp h2 hd
    obtain ⟨i,rfl⟩ := primeAt_covers hp
    have hi := (BoundedSubstitution.support_of_tuple canon i).mp
      ((BoundedSubstitution.prime_dvd_iff_coordinate i hz).mp hd)
    have ne : i≠0 := fun eq => (ne_of_lt h2) (by rw [eq,prime_zero])
    obtain ⟨lt,hm⟩ := (h i hi).resolve_left ne
    exact ⟨coordinate i z,lt,(BoundedPrimePower.prime_coordinate i _ z).mpr rfl,hm⟩

theorem two_divides {z : M} (canon : primeProduct z (length z)=z) : (2:M)∣z ↔ 0<length z := by
  have hz := (prefix_pos z _).trans_eq canon
  simpa only [prime_zero] using
    (BoundedSubstitution.prime_dvd_iff_coordinate (0:M) hz).trans (BoundedSubstitution.support_of_tuple canon 0)

theorem rule_eval {V F : 𝚺₀.Semisentence 1} (hV : ∀ z : M, V.val.Evalb ![z] ↔ letter 25 z)
    (hF : ∀ z : M, F.val.Evalb ![z] ↔ letter 29 z) (z C : M) :
    (rule V F).val.Evalb ![z,C] ↔ termRule {i | i∈C} z := by
  by_cases hc : primeProduct z (length z)=z
  · have hz := (prefix_pos z _).trans_eq hc
    have tail : finalPrimeTest.val.Evalb ![3,z] ↔ length z=2 := by
      simpa only [primeAt_one,one_add_one_eq_two,eq_comm] using finalPrime_at hc (1:M)
    have succ : successorRule.val.Evalb ![z,C] ↔ length z=2 ∧ coordinate 0 z=23 ∧
        coordinate 1 z<z ∧ coordinate 1 z∈C := by
      simp [successorRule,tail,val_two,val_three,coordinate_lt hz,numeral_eq_natCast_app,eq_comm]
    have fn : (functionRule F).val.Evalb ![z,C] ↔
        0<length z ∧ letter 29 (coordinate 0 z) ∧ arguments z C := by
      simp [functionRule,two_divides hc,val_two,hF,coordinate_lt hz,argument_eval hc]
    simp [rule,termRule,canonical_eval,hc,hV,succ,fn,arguments,numeral_eq_natCast_app]
  · simp [rule,termRule,canonical_eval,hc,hV,numeral_eq_natCast_app]

end Models
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedTerm
