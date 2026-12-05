/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

import CategoricalEssentialIncompleteness.V46SequentialSyntaxRules

/-! Check the exact printed functors and permit all their coefficient objects to vary over `P`. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46
open CategoricalEssentialIncompleteness.V46.SequentialSyntaxRules

universe v u
variable {D : Type u} [Category.{v} D]

example [Regular D] {N : ℕ} {F : D} (R : RulePresentation F N) (Q : Over F) :
    Over.mk (R.ruleConclusion Q 0) ≅ Over.mk (R.conclusion 0) := nullaryRuleIso R Q

variable [HasColimitsOfShape ℕ D] [HasFiniteCoproducts D]
  [PreservesFiniteLimits (colim : (ℕ ⥤ D) ⥤ D)]

attribute [local instance] SequentialSliceColimits.sliceHasFiniteLimits RegularSlices.regular

example [HasFiniteLimits D] (P : D) (V : Over P) :
    Σ A : Endofunctor.Algebra (listFunctor V), IsInitial A := listInitialInSlice P V

example [HasFiniteLimits D] (P : D) (V : Over P) (σ π : ℕ → Over P) (d : ℕ) :
    Σ A : Endofunctor.Algebra (SyntaxPolynomial.jointFunctor
      (SyntaxPolynomial.termExpression V σ d) (SyntaxPolynomial.formulaExpression V π d)),
      IsInitial A := syntaxInitialInSlice P _ _

example [Regular D] (P : D) {F : Over P} {N : ℕ} (R : RulePresentation F N) :
    Σ A : Endofunctor.Algebra R.inference, IsInitial A := inferenceInitialInSlice P R

#check SequentialSliceColimits.constantPreservesSequential
#check prod_preservesSequential
#check polynomial_preservesSequential
#check joint_preservesSequential
#check list_preservesSequential
#check finitePower_preservesSequential
#check ruleSummand_preservesSequential
#check inference_preservesSequential
#check nullaryRuleIso
#check listInitialInSlice
#check syntaxInitialInSlice
#check inferenceInitialInSlice
#print axioms prod_preservesSequential
#print axioms polynomial_preservesSequential
#print axioms list_preservesSequential
#print axioms finitePower_preservesSequential
#print axioms ruleSummand_preservesSequential
#print axioms inference_preservesSequential
#print axioms nullaryRuleIso
#print axioms listInitialInSlice
#print axioms syntaxInitialInSlice
#print axioms inferenceInitialInSlice
