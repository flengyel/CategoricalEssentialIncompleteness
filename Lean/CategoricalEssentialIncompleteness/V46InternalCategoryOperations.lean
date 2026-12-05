module

public import CategoricalEssentialIncompleteness.V46GraphActionMorphisms

/-! # Identities and composition of an internal category -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]

structure InternalCategoryData (V E : D) where
  source : E ⟶ V
  target : E ⟶ V
  identity : V ⟶ E
  composition : pullback target source ⟶ E
  identity_source : identity ≫ source = 𝟙 _
  identity_target : identity ≫ target = 𝟙 _
  composition_source : composition ≫ source = pullback.fst target source ≫ source
  composition_target : composition ≫ target = pullback.snd target source ≫ target

namespace InternalCategoryData
variable {V E U : D} (B : InternalCategoryData V E)

def compose (a b : U ⟶ E) (h : a ≫ B.target = b ≫ B.source) : U ⟶ E := pullback.lift a b h ≫ B.composition

omit [FinitaryExtensive D] in
@[reassoc] theorem compose_source (a b : U ⟶ E) (h) : B.compose a b h ≫ B.source = a ≫ B.source := by
  simp [compose, B.composition_source]
omit [FinitaryExtensive D] in
@[reassoc] theorem compose_target (a b : U ⟶ E) (h) : B.compose a b h ≫ B.target = b ≫ B.target := by
  simp [compose, B.composition_target]

omit [FinitaryExtensive D] in
theorem precompose {Z : D} (z : Z ⟶ U) (a b : U ⟶ E) (h) :
    z ≫ B.compose a b h = B.compose (z ≫ a) (z ≫ b) (by simp [h]) := by
  unfold compose
  rw [← Category.assoc]
  apply congrArg (· ≫ B.composition)
  apply pullback.hom_ext <;> simp

end InternalCategoryData

structure InternalCategoryOn (V E : D) extends InternalCategoryData V E where
  identity_compose : ∀ {U : D} (b : U ⟶ E),
    toInternalCategoryData.compose ((b ≫ source) ≫ identity) b (by change ((b ≫ source) ≫ identity) ≫ target = b ≫ source; rw [Category.assoc, identity_target, Category.comp_id]) = b
  compose_identity : ∀ {U : D} (a : U ⟶ E),
    toInternalCategoryData.compose a ((a ≫ target) ≫ identity) (by change a ≫ target = ((a ≫ target) ≫ identity) ≫ source; rw [Category.assoc, identity_source, Category.comp_id]) = a
  associative : ∀ {U : D} (a b c : U ⟶ E) (h : a ≫ target = b ≫ source) (k : b ≫ target = c ≫ source),
    toInternalCategoryData.compose (toInternalCategoryData.compose a b h) c ((toInternalCategoryData.compose_target ..).trans k) =
      toInternalCategoryData.compose a (toInternalCategoryData.compose b c k) (h.trans (toInternalCategoryData.compose_source ..).symm)

namespace InternalGraphPaths
variable {E V U : D} (L : StableListAlgebra E) (M : StableListAlgebra V) (s t : E ⟶ V)
local notation "H" => paths L M s t

def categoryData : InternalCategoryData V (H) where
  source := source L M s t
  target := target L M s t
  identity := identityPath L M s t
  composition := composition L M s t
  identity_source := identity_source L M s t
  identity_target := identity_target L M s t
  composition_source := compose_source L M s t _ _ _
  composition_target := compose_target L M s t _ _ _

theorem category_compose (a b : U ⟶ H) (h : a ≫ target L M s t = b ≫ source L M s t) :
    (categoryData L M s t).compose a b h = compose L M s t a b h := by
  unfold InternalCategoryData.compose
  change pullback.lift a b h ≫ compose L M s t (pullback.fst _ _) (pullback.snd _ _) pullback.condition = _
  rw [precompose_compose]
  apply compose_congr L M <;> simp

def internalCategory : InternalCategoryOn V (H) where
  toInternalCategoryData := categoryData L M s t
  identity_compose b := (category_compose L M s t _ b _).trans (identity_compose L M s t b)
  compose_identity a := (category_compose L M s t a _ _).trans (compose_identity L M s t a)
  associative a b c h k := by
    simp only [category_compose]
    exact compose_assoc L M s t a b c h k

end InternalGraphPaths
end CategoricalEssentialIncompleteness.V46
