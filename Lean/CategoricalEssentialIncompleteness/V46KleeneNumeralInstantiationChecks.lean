/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneNumeralInstantiation

/-! # The Df9 instantiation of an arbitrary derived equation in PA -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoricalEssentialIncompleteness.V46.KleeneEquational
open Arithmetic PrimeCoordinates PrimeCoordinates.NumeralInstantiation
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example {z p x : M} (hp : derives z p) (hd : equationOK (coordinate 0 p))
    (ho : occurs (coordinate 0 p) x) (n : M) :
    derives z (unaryApplicationNumber (substitutionValue x (numeralValue n) (coordinate 0 p)) p) :=
  derive_instance hp hd ho n

example : 𝗣𝗔 ⊢ boundsSentence equationTest termGraph occurrenceTest substitutionValueGraph :=
  bounds_PA

#print axioms occurrence_bounds
#print axioms equation_occurrence_bounds
#print axioms unaryStep_iff
#print axioms instantiate
#print axioms derive_unary
#print axioms derive_instance
#print axioms bounds_PA
