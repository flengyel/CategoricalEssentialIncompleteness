/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneSystemCoordinatesPA

/-! # Kleene's prime coordinates and last equation in Peano arithmetic -/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates

example : 𝗣𝗔 ⊢ primeLaws := prime_PA
example : 𝗣𝗔 ⊢ coordinateLaws := coordinates_PA

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (c z : M) :
    lastGraph.val.Evalb ![c, z] ↔ c = coordinate (length z - 1) z := lastGraph_eval c z

example (z : ℕ) : finalEquation z = Rules.lastEquation z := finalEquation_nat z

example (z k : ℕ) :
    primeProduct z k = tuple ((List.range k).map (fun i => component i z)) :=
  prefix_nat z k

#print axioms prime_PA
#print axioms coordinates_PA
#print axioms coordinate_lt
#print axioms finalEquation_nat
#print axioms prefix_nat

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
