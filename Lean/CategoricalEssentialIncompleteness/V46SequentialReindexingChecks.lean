module

import CategoricalEssentialIncompleteness.V46SequentialReindexing

/-! All three constructors use the actual transported algebra, with varying coefficients
and rules, over arbitrary parameter morphisms. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness CategoricalEssentialIncompleteness.V46
open SequentialReindexing
attribute [local instance] SequentialSliceColimits.sliceHasFiniteLimits RegularSlices.regular
attribute [local instance] pullbackPreservesFiniteCoproducts
universe v u
variable {C : Type u} [Category.{v} C] [Regular C] [FinitaryExtensive C]
  [HasColimitsOfShape ℕ C] [PreservesFiniteLimits (colim : (ℕ ⥤ C) ⥤ C)]
  {P Q : C} (u : Q ⟶ P)

example (V : Over P) :
    IsInitial (SequentialInitialAlgebra.mapAlgebra _ _ (Over.pullback u)
      (listComparison (Over.pullback u) V).symm (SequentialSyntaxRules.listInitialInSlice P V).1) :=
  reindexedListInitial u V

example (V : Over P) (σ π : ℕ → Over P) (d : ℕ) :
    let p := SyntaxPolynomial.termExpression V σ d
    let q := SyntaxPolynomial.formulaExpression V π d
    IsInitial (SequentialInitialAlgebra.mapAlgebra _ _ ((Over.pullback u).prod (Over.pullback u))
      (syntaxComparison (Over.pullback u) p q).symm
      (SequentialSyntaxRules.syntaxInitialInSlice P p q).1) :=
  reindexedSyntaxInitial u _ _

example {F : Over P} {N : ℕ} (R : RulePresentation F N) :
    IsInitial (SequentialInitialAlgebra.mapAlgebra _ _ (Over.post (Over.pullback u))
      (FiniteInferenceEvaluation.comparison (Over.pullback u) R).symm
      (SequentialSyntaxRules.inferenceInitialInSlice P R).1) :=
  reindexedInferenceInitial u R

#print axioms mappedInitial
#print axioms listComparison
#print axioms syntaxComparison
#print axioms FiniteInferenceEvaluation.comparison
#print axioms pullbackPreservesFiniteCoproducts
#print axioms mappedListInitial
#print axioms mappedSyntaxInitial
#print axioms mappedInferenceInitial
#print axioms reindexedListInitial
#print axioms reindexedSyntaxInitial
#print axioms reindexedInferenceInitial

example (V : C) (σ π : ℕ → C) (d : ℕ) (E : DecidableVariables V) : CategoricalSyntax V σ π d :=
  categoricalSyntax V σ π d E

example (V : C) (T : C) :
    IsInitial (((stableList V).algebra.withParameters T).asAlgebra) :=
  (stableList V).stable T

#print axioms constantPreservesSequential
#print axioms constantMappedAlgebra_eq
#print axioms constantMappedListAlgebra_eq
#print axioms syntaxWithParameters
#print axioms stableList
#print axioms categoricalSyntax
