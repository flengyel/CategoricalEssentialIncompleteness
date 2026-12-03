/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneInstantiatedDeductions

/-! # An internal numeral instance of a deduction, including an absent variable -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoricalEssentialIncompleteness.V46.KleeneEquational
open Arithmetic PrimeCoordinates PrimeCoordinates.InstantiatedDeductions
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example {z p x : M} (hp : derives z p) (hx : letter 25 x) (n : M) :
    derives z (instantiateProof p x n) ∧ coordinate 0 (instantiateProof p x n)=
      substitutionValue x (numeralValue n) (coordinate 0 p) :=
  instantiateProof_correct hp hx n

example : 𝗣𝗔 ⊢ instantiationSentence deductionTest (letterDef 25) componentGraph
    numeralGraph substitutionValueGraph proofGraph := instantiation_PA

#print axioms substituted_term
#print axioms substituted_equation
#print axioms derived_equation
#print axioms substitution_of_fixed_zero
#print axioms instantiateProof_correct
#print axioms instantiation_PA
#print axioms instantiateProof_primrec
