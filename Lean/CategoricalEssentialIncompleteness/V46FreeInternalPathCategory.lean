module

public import CategoricalEssentialIncompleteness.V46InternalPathFunctorLaws
public import CategoricalEssentialIncompleteness.V46PathPrefixInduction

/-! # The free internal category on a graph

Every graph morphism into the underlying graph of an internal category
extends to a unique internal functor on paths.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V O H U : D} {s t : E ⟶ V} {B : InternalCategoryOn O H}
namespace Interpretation
variable (J : Interpretation s t B) (L : StableListAlgebra E) (M : StableListAlgebra V)
local notation "S" => InternalGraphPaths.source L M s t
local notation "T" => InternalGraphPaths.target L M s t

/-- The arrow map of an internal functor with the specified vertex and generating-edge maps. -/
structure Extends (f : paths L M s t ⟶ H) : Prop where
  source : f ≫ B.source = (S) ≫ J.vertices
  target : f ≫ B.target = (T) ≫ J.vertices
  identity : identityPath L M s t ≫ f = J.vertices ≫ B.identity
  edge : edgePath L M s t ≫ f = J.edges
  composition : ∀ {U : D} (p q : U ⟶ paths L M s t) (h : p ≫ (T) = q ≫ (S)),
    compose L M s t p q h ≫ f = B.compose (p ≫ f) (q ≫ f)
      (by rw [Category.assoc, target, ← Category.assoc, h, Category.assoc, Category.assoc, source])

def functorMap : paths L M s t ⟶ H := J.evaluatePath L M (𝟙 _)

theorem functorMap_apply (p : U ⟶ paths L M s t) : p ≫ J.functorMap L M = J.evaluatePath L M p := by
  rw [functorMap, J.evaluate_precompose, Category.comp_id]

theorem functor_extends : J.Extends L M (J.functorMap L M) where
  source := by simpa [functorMap] using J.evaluate_source L M (𝟙 _)
  target := by simpa [functorMap] using J.evaluate_target L M (𝟙 _)
  identity := (J.functorMap_apply L M _).trans (by simpa using J.evaluate_identity L M (𝟙 _))
  edge := (J.functorMap_apply L M _).trans (by simpa using J.evaluate_edge L M (𝟙 _))
  composition p q h := by simp only [functorMap_apply, J.evaluate_compose]

theorem existsUniqueFunctor (N : StableListAlgebra (⊤_ D)) : ∃! f, J.Extends L M f := by
  refine ⟨J.functorMap L M, J.functor_extends L M, ?_⟩
  intro g hg
  let hf := J.functor_extends L M
  apply prefix_induction L M N s t g (J.functorMap L M) (hg.identity.trans hf.identity.symm)
  intro Z p e h hp
  have he : (e ≫ edgePath L M s t) ≫ g = (e ≫ edgePath L M s t) ≫ J.functorMap L M := by
    simp only [Category.assoc, hg.edge, hf.edge]
  apply (hg.composition p _ h).trans
  apply Eq.trans _ (hf.composition p _ h).symm
  simp only [hp, he]

end Interpretation
end CategoricalEssentialIncompleteness.V46.InternalGraphPaths
