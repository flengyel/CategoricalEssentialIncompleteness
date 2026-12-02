module

public import CategoricalEssentialIncompleteness.V46ParameterizedListCriterion
public import CategoricalEssentialIncompleteness.V46FreeInternalPathCategoryChecks
public import CategoricalEssentialIncompleteness.V46FreePathActions
public import CategoricalEssentialIncompleteness.V46NonemptyPathReindexing
public import CategoricalEssentialIncompleteness.V46PathPrefixInductionChecks
public import CategoricalEssentialIncompleteness.V46SyntaxFromParameterizedListsChecks
public import CategoricalEssentialIncompleteness.V46ReindexedRuleInitialityChecks
public import CategoricalEssentialIncompleteness.V46ListFormulaRecognitionChecks
public import CategoricalEssentialIncompleteness.V46ListsFromSyntaxChecks

/-! # The list criterion, free path actions and their change of base -/

@[expose] public section
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X)
variable {V E I : D} {s t : E ⟶ V} {ρ : I ⟶ V}

example (A : InternalGraphPaths.Action s t ρ) : ∃! k, InternalGraphPaths.Action.Extends (lists E) (lists V) A k :=
  InternalGraphPaths.Action.existsUniqueAction (lists E) (lists V) A

#print axioms parameterizedLists_iff_nullarySyntax
#print axioms InternalGraphPaths.Action.existsUniqueAction
#print axioms InternalGraphPaths.FunctorComparison.targetParts_square
#print axioms InternalGraphPaths.FunctorComparison.nonemptyIso
#print axioms InternalGraphPaths.FunctorComparison.mapNonempty

end CategoricalEssentialIncompleteness.V46
