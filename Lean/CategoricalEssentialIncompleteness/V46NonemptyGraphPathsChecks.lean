module

public import CategoricalEssentialIncompleteness.V46NonemptyGraphPaths

/-! # Identities and the equalizer of nonempty edge words -/

@[expose] public section
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V : D} (L : StableListAlgebra E) (M : StableListAlgebra V) (s t : E ⟶ V)

example : V ⨿ equalizer (targetsWithoutLast L M t) (sourcesWithoutFirst L M s) ≅ paths L M s t :=
  identityNonemptyIso L M s t

#print axioms StableListAlgebra.splitLast_snoc
#print axioms InternalGraphPaths.parts_of_path
#print axioms InternalGraphPaths.identityPullback
#print axioms InternalGraphPaths.nonemptyPullback
#print axioms InternalGraphPaths.pathsColimit
#print axioms InternalGraphPaths.identityNonemptyIso

end CategoricalEssentialIncompleteness.V46.InternalGraphPaths
