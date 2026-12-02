/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneInitialDeductionPA

/-! # Kleene's one-node deductions in models of PA -/

@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic
open PrimitiveRecursiveTags

section
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (c : M) : coordinate 0 (power 2 c) = c := coordinate_zero_power c

example (z w : M) : initialTest.sigma.val.Evalb ![z,w] ↔
    ∃ c, (systemOK z ∧ ∃ i < length z, c = coordinate i z) ∧ w = power 2 c :=
  (initial_sigma z w).trans (isInitial_iff z w)

example (z c : M) :
    initialTest.pi.val.Evalb ![z,power 2 c] ↔ memberTest.sigma.val.Evalb ![z,c] :=
  (initial_pi z (power 2 c)).trans ((isInitial_power z c).trans (member_sigma z c).symm)

example : (∀ z w : M, isInitial z w ↔ Rules.isLeaf z w) ↔
    (∀ z c : M, memberAt z c ↔ interpret Rules.member ⟪z,c⟫ = 1) :=
  initial_agreement_iff

end

example (z w : ℕ) : initialTest.sigma.val.Evalb ![z,w] ↔ initialDeduction z w :=
  (initial_sigma z w).trans (isInitial_nat z w)

example : 𝗣𝗔 ⊢ initialLaws := initial_PA

#print axioms coordinate_zero_power
#print axioms initial_PA
#print axioms initial_agreement_iff
#print axioms initial_agreement_nat

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
