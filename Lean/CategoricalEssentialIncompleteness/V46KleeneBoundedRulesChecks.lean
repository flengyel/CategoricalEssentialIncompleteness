/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedRulesComputation
public import CategoricalEssentialIncompleteness.V46KleeneGroundSectionPA

/-! # Types of the original Df12 and Df13 tests -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedRules
open KleeneEquational.Arithmetic
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example : 𝚺₀.Semisentence 2 := deductionTest
example : 𝚺₀.Semisentence 3 := firstTest
example (z w : M) : deductionTest.val.Evalb ![w,z] ↔ derives z w := deduction_eval z w
example (z x w : M) : firstTest.val.Evalb ![z,x,w] ↔ firstAccepted z x w := first_eval z x w
example (z x w : ℕ) : firstTest.val.Evalb ![z,x,w] ↔ leastDeduction z x w := first_nat z x w

example (x y : M) : firstTest.val.Evalb ![GroundSection.program x y,x,GroundSection.program x y] :=
  (first_eval _ _ _).mpr (GroundSection.least_computation x y)

example (z x w y : M) (hw : firstTest.val.Evalb ![z,x,w]) :
    outputNumeral.val.Evalb ![w,y] ↔ rawOutputGraph.val.Evalb ![w,y] :=
  output_at ((first_eval _ _ _).mp hw) y

#print axioms systemTest_eval
#print axioms unaryStep_eval
#print axioms binaryStep_eval
#print axioms deduction_PA
#print axioms first_PA
#print axioms first_nat
#print axioms output_at

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedRules
