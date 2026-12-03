/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedPrimePower

/-! # The bounded valuation in every model of PA -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedPrimePower
open KleeneEquational.Arithmetic

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (b k y : M) (hb : 1<b) :
    test.val.Evalb ![y,k,b] ↔ y=power b k := test_eval b k y hb

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (i j n : M) :
    valuation.val.Evalb ![j,primeAt i,n] ↔ j=coordinate i n := prime_coordinate i j n

example : 𝗣𝗔 ⊢ valuationLaw valuation exponentGraph := valuation_PA

#print axioms last_power
#print axioms power_certificate
#print axioms test_eval
#print axioms prime_coordinate
#print axioms valuation_PA

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedPrimePower
