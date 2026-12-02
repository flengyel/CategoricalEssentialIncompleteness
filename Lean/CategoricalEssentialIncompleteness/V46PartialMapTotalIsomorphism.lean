/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PartialMapTotals
public import Mathlib.CategoryTheory.Category.Cat

/-! # The canonical isomorphism for total partial maps

After Lemma A.7, the manuscript identifies the total category of monic spans
with the original category. The ordinary morphism represented by a total
span supplies the inverse functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46.PartialMaps

namespace CategoricalEssentialIncompleteness.V46.PartialMaps

universe u v
variable {D : Type u} [Category.{v} D] [HasPullbacks D]

/-- The inverse functor takes a total span to the morphism obtained by inverting its left leg. -/
noncomputable def fromTotal : Tot D ⥤ D where
  obj X := X.obj.obj
  map f := totalValue f.hom f.property
  map_id X := by
    apply @ofTotal_injective D _ _ X.obj X.obj
    rw [ofTotal_totalValue, ofTotal_id]
    rfl
  map_comp {X Y Z} f g := by
    apply @ofTotal_injective D _ _ X.obj Z.obj
    rw [ofTotal_totalValue, ofTotal_comp, ofTotal_totalValue, ofTotal_totalValue]
    rfl

theorem toTotal_comp_fromTotal : toTotal (D := D) ⋙ fromTotal = 𝟭 D := by
  apply Functor.hext
  · intro X
    rfl
  intro X Y f
  apply heq_of_eq
  exact totalValue_ofTotal f

theorem fromTotal_comp_toTotal : fromTotal (D := D) ⋙ toTotal = 𝟭 (Tot D) := by
  apply Functor.hext
  · intro X
    rfl
  intro X Y f
  apply heq_of_eq
  apply WideSubcategory.hom_ext
  exact ofTotal_totalValue f.hom f.property

/-- In a common hom universe the two functors form an isomorphism in Cat. -/
noncomputable def totalCategoryIso (E : Type u) [Category.{max u v} E] [HasPullbacks E] :
    Cat.of E ≅ Cat.of (Tot E) where
  hom := (toTotal (D := E)).toCatHom
  inv := (fromTotal (D := E)).toCatHom
  hom_inv_id := congrArg Functor.toCatHom (toTotal_comp_fromTotal (D := E))
  inv_hom_id := congrArg Functor.toCatHom (fromTotal_comp_toTotal (D := E))

end CategoricalEssentialIncompleteness.V46.PartialMaps
