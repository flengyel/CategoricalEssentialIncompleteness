module

public import CategoricalEssentialIncompleteness.V46FreeInternalPathCategory
public import CategoricalEssentialIncompleteness.V46NonemptyGraphPathsChecks

/-! # Existence and uniqueness of the internal functor interpreting paths -/

@[expose] public section
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {V E O H : D} (lists : (X : D) → StableListAlgebra X)
variable {s t : E ⟶ V} {B : InternalCategoryOn O H}

example : InternalCategoryOn V (paths (lists E) (lists V) s t) :=
  internalCategory (lists E) (lists V) s t

example (J : Interpretation s t B) : ∃! f, J.Extends (lists E) (lists V) f :=
  J.existsUniqueFunctor (lists E) (lists V) (lists _)

#print axioms InternalGraphPaths.internalCategory
#print axioms InternalGraphPaths.Action.Hom.evaluate
#print axioms Interpretation.evaluate_from
#print axioms Interpretation.evaluate_compose
#print axioms Interpretation.evaluate_edge
#print axioms Interpretation.functor_extends
#print axioms Interpretation.existsUniqueFunctor

end CategoricalEssentialIncompleteness.V46.InternalGraphPaths
