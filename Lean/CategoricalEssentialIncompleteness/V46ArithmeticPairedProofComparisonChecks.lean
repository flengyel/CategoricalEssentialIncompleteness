/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46ArithmeticPairedProofNodeValues
public import CategoricalEssentialIncompleteness.V46ArithmeticPairedProofImages

/-! # Arithmetic paired derivations and the fixed provability predicate -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoryTheory
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
namespace CategoricalEssentialIncompleteness.V46.NumericalArithmetic.PairedProofComparisonChecks
open PairedProofComparison
variable (Γ : Carrier)

example : (sentenceObject Γ).dimension = 1 := rfl

example : sentenceObject Γ ≅ numericalInterpretation.obj (syntacticDomain Γ) := rho Γ

example (s : NumericalTuples.Point ProofImage.sentenceObject) :
    (∃ p : NumericalTuples.Point (sentenceObject Γ), (conclusion Γ).toFun p = s) ↔
      (ArithmeticLiteralModel.theoremPredicate Γ).val.Evalb (M := ℕ) ![s.val] := fixed_provability Γ s

#print axioms NumericalDerivation.PairedCodes.node_domain
#print axioms NumericalDerivation.PairedCodes.constructor_value
#print axioms NumericalDerivation.PairedCodes.input_label_value
#print axioms SyntacticDerivation.RecursiveCodes.treeConstructor_value
#print axioms matchedInputs_label
#print axioms matchedInputs_children
#print axioms relabel_constructor
#print axioms inverse_relabel_constructor
#print axioms source_node
#print axioms target_node
#print axioms relabel_node_label
#print axioms inverse_relabel_node_label
#print axioms full_conclusion
#print axioms rho_conclusion
#print axioms canonical_forward_program
#print axioms canonical_backward_program
#print axioms canonical_conclusion
#print axioms isImage
#print axioms fixed_provability

end CategoricalEssentialIncompleteness.V46.NumericalArithmetic.PairedProofComparisonChecks
