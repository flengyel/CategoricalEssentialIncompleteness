/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrincipalComputationPA

/-! # Df12, Df13 and the least raw witness

These statements retain the system code, subdeduction codes, input and raw
witness as independent arithmetic parameters. The last three ordinary
predicates come from Kleene's term and inference tests and a finite
deduction table. The internal outputs use Df15 on the least raw witness.
-/

@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (z w : M) : deductionTest.pi.val.Evalb ![w,z] ↔ isInitial z w ∨
    (unaryNode w (coordinate 1 w) ∧ derives z (coordinate 1 w)) ∨
    (binaryNode w (coordinate 1 w) (coordinate 2 w) ∧ derives z (coordinate 1 w) ∧ derives z (coordinate 2 w)) :=
  (deduction_pi w z).trans (derives_iff z w)

example (z x w : M) : acceptedTest.sigma.val.Evalb ![z,x,w] ↔
    derives z w ∧ letter 29 (coordinate 0 (coordinate 1 (finalEquation z))) ∧
    coordinate 0 w=Rules.expectedEquation (principalFunction z) x (coordinate 2 (coordinate 0 w)) ∧
    numeralCode (coordinate 2 (coordinate 0 w)) := accepted_sigma z x w

example (z x w : M) : firstAcceptedTest.pi.val.Evalb ![z,x,w] ↔
    accepted z x w ∧ ∀ t<w, ¬accepted z x t := firstAccepted_pi z x w

example (z x y : M) : computationGraph.val.Evalb ![z,x,y] ↔
    ∃ w : M, firstAccepted z x w ∧ coordinate 2 (coordinate 0 w)=numeralValue y := by
  rw [computationGraph_eval]
  exact exists_congr fun _ => and_congr_right fun h => principalConclusion_output h.1.2 y

end Models

example (z w : ℕ) : deductionTest.sigma.val.Evalb ![w,z] ↔ deduction z w :=
  (deduction_sigma w z).trans (derives_nat z w)

example (z x w : ℕ) : acceptedTest.pi.val.Evalb ![z,x,w] ↔ successfulDeduction z x w :=
  (accepted_pi z x w).trans (accepted_nat z x w)

example (z x w : ℕ) : firstAcceptedTest.sigma.val.Evalb ![z,x,w] ↔ leastDeduction z x w :=
  (firstAccepted_sigma z x w).trans (firstAccepted_nat z x w)

example (z x y : ℕ) : computationGraph.val.Evalb ![z,x,y] ↔ evaluation z x y := computationGraph_nat z x y

example : 𝗣𝗔 ⊢ deductionLaws := deduction_PA
example : 𝗣𝗔 ⊢ computationLaws := computation_PA

#print axioms derives_iff
#print axioms derives_nat
#print axioms principalConclusion_output
#print axioms computationGraph_nat
#print axioms deduction_PA
#print axioms computation_PA

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
