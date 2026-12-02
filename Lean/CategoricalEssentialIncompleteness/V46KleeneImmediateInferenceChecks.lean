/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBinaryInferencePA

/-! # The local inferences of Kleene's §56

Kleene, *Introduction to Metamathematics*, §56, pp. 277–278, gives the
substitution and occurrence tests in Df7 and Df8 and the immediate
inferences in Df9 and Df10. Df12, pp. 278–279, uses the latter two tests
at a node with one or two premises. The declarations below compare the
individual tests on every ordinary code and give their two arithmetic
formulas the same interpretation in every model of PA. The compound clause
of Df7 also characterizes the result by the length, head and coordinates of
its prime tuple. Uniform recovery of these coordinates for internally long
products is a further requirement for that characterization. The recursive
deduction relation, the principal function of a system and the native
uniform interpreter are subsequent constructions.
-/

@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic

section
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (e x : M) : occurrenceTest.sigma.val.Evalb ![e,x] ↔
    letter 25 x ∧ (term e ∨ equationOK e) ∧ substitutionValue x 21 e ≠ e := occurrence_sigma e x

example (e x : M) : occurs e x ↔ letter 25 x ∧ (term e ∨ equationOK e) ∧ ¬substitutes e e 21 x :=
  occurs_iff_not_substitutes e x

example (c d : M) : unaryInferenceTest.pi.val.Evalb ![c,d] ↔
    equationOK d ∧ ∃ x<d, ∃ n<c, occurs d x ∧ numeralCode n ∧ substitutes c d n x :=
  unaryInference_pi c d

example (e : M) : numericalEquationTest.sigma.val.Evalb ![e] ↔
    equationOK e ∧ numericalApp (coordinate 1 e) ∧ numeralCode (coordinate 2 e) :=
  numericalEquation_sigma e

example (d : M) : closedEquationTest.pi.val.Evalb ![d] ↔
    equationOK d ∧ ∀ x<d, ¬occurs d x := closedEquation_pi d

example (c d e : M) : binaryInferenceTest.pi.val.Evalb ![c,d,e] ↔
    numericalEq e ∧ closedEq d ∧ c=equationNumber (coordinate 1 d) (coordinate 2 c) ∧
    ∃ u<d, term u ∧ occurs u 25 ∧ substitutionValue 25 (coordinate 1 e) u=coordinate 2 d ∧
      substitutionValue 25 (coordinate 2 e) u=coordinate 2 c :=
  (binaryInference_pi c d e).trans (binaryStep_values c d e)

end

example (d e t x : ℕ) : substitutionTest.sigma.val.Evalb ![d,e,t,x] ↔ substitution d e t x :=
  (substitution_sigma d e t x).trans (substitutes_nat d e t x)

example (e x : ℕ) : occurrenceTest.pi.val.Evalb ![e,x] ↔ containsVariable e x :=
  (occurrence_pi e x).trans (occurs_nat e x)

example (c d : ℕ) : unaryInferenceTest.sigma.val.Evalb ![c,d] ↔ unaryInference c d :=
  (unaryInference_sigma c d).trans (unaryStep_nat c d)

example (c d e : ℕ) : binaryInferenceTest.sigma.val.Evalb ![c,d,e] ↔ binaryInference c d e :=
  (binaryInference_sigma c d e).trans (binaryStep_nat c d e)

example : 𝗣𝗔 ⊢ unaryInferenceLaws := unaryInference_PA
example : 𝗣𝗔 ⊢ binaryInferenceLaws := binaryInference_PA

#print axioms occurs_nat
#print axioms unaryStep_nat
#print axioms binaryStep_nat
#print axioms unaryInference_PA
#print axioms binaryInference_PA

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
