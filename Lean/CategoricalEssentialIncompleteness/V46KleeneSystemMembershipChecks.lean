/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneSystemMembershipPA

/-! # Kleene's terms, equations and equation systems in PA -/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (z : M) :
    term z ↔ termRule {a | term a} z := term_iff z

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (z c : M) :
    memberTest.sigma.val.Evalb ![z, c] ↔ systemOK z ∧ ∃ i < length z, c = coordinate i z :=
  member_sigma z c

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (z c : M) :
    memberTest.pi.val.Evalb ![z, c] ↔ systemOK z ∧ ∃ i < length z, c = coordinate i z :=
  member_pi z c

example (z : ℕ) : term z ↔ isTerm z := term_nat z
example (e : ℕ) : equationOK e ↔ isEquation e := equationOK_nat e
example (z : ℕ) : systemOK z ↔ isSystem z := systemOK_nat z
example (z c : ℕ) : memberAt z c ↔ systemMember z c := memberAt_nat z c
example : 𝗣𝗔 ⊢ membershipLaws := membership_PA

#print axioms term_iff
#print axioms term_nat
#print axioms equationOK_nat
#print axioms systemOK_nat
#print axioms memberAt_nat
#print axioms membership_PA

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
