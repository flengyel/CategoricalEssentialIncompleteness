/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46DominicalDiagonal

/-! # Inverse images of complementary domains

In §3.3 both inverse images along the total diagonal morphism are empty.
Di Paola and Heller’s Proposition 7.2(iii) then gives the displayed
equation between their union and the inverse image of the union.
-/

@[expose] public section

open CategoryTheory CategoryTheory.RestrictionCategory
open CategoryTheory.PCategoryStruct CategoryTheory.CoprodStruct CategoryTheory.HasCoproducts
open CategoryTheory.Limits CategoricalEssentialIncompleteness.LocalConnectedness

namespace CategoricalEssentialIncompleteness.V46.DominicalDiagonal

universe u v
variable {C : Type u} [Category.{v} C] [PCategoryStruct C] [PCategory C]
variable [HasZeroMorphisms C] [RestrictionZero C] [Ranges C]
variable [CoprodStruct C] [CategoryTheory.HasCoproducts C]

/-- The inverse image of the union of two complementary domains with empty inverse images. -/
theorem pull_union_of_empty_inverse_images {X Y : C} {a b : Idem Y}
    (cover : Complementary a b) (f : X ⟶ Y)
    (ha : Idem.pull f a = ⊥) (hb : Idem.pull f b = ⊥) :
    Idem.pull f (a ⊔ b) = Idem.pull f a ⊔ Idem.pull f b := by
  have zero := zero_of_empty_preimages
    cover f ha hb
  rw [ha, hb, sup_idem, zero]
  apply Idem.ext
  simp only [Idem.pull_hom, zero_comp, Idem.bot_hom, RestrictionZero.restrict_zero]

/-- The three equalities printed after the two inequalities for a separator. -/
theorem top_eq_pull_union_of_empty_inverse_images {X Y : C} {a b : Idem Y}
    (cover : Complementary a b) (f : X ⟶ Y) (hf : isTotal f)
    (ha : Idem.pull f a = ⊥) (hb : Idem.pull f b = ⊥) :
    (⊤ : Idem X) = Idem.pull f (a ⊔ b) ∧
      Idem.pull f (a ⊔ b) = Idem.pull f a ⊔ Idem.pull f b ∧
      Idem.pull f a ⊔ Idem.pull f b = ⊥ := by
  refine ⟨?_, pull_union_of_empty_inverse_images cover f ha hb, ?_⟩
  · rw [cover.cover, Idem.pull_top_of_total f hf]
  · rw [ha, hb, sup_idem]

end CategoricalEssentialIncompleteness.V46.DominicalDiagonal
