/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.RestrictionRanges
public import CategoricalEssentialIncompleteness.V46SplitRangeFactorization

/-! # Range axioms from agreement

For the range of a morphism in §2.1, agreement on the morphism implies agreement
on its range. Cockett, Guo and Hofstra use this law in §4.11 and Lemma 4.12 of
*Range categories I*. It gives the restriction and composition equations of
their Definition 2.12 for the given range operation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.V46

namespace CategoricalEssentialIncompleteness.V46.RangeOperation

universe u v
variable {C : Type u} [Category.{v} C] [RestrictionCategory C] [Ranges C]

theorem range_comp_restriction {X Y : C} (f : X ⟶ Y) (e : Idem Y) :
    Ranges.range (f ≫ e.hom) = Ranges.range f ⊓ e := by
  apply le_antisymm
  · apply le_inf
    · apply Ranges.least
      rw [Category.assoc, e.comm (Ranges.range f), ← Category.assoc, Ranges.receives]
    · apply Ranges.least
      rw [Category.assoc, e.idem]
  · have receives := Ranges.receives (f ≫ e.hom)
    have agree := Ranges.agreement f (e.hom ≫ (Ranges.range (f ≫ e.hom)).hom) e.hom
      (by simpa only [Category.assoc] using receives)
    change ((Ranges.range f).hom ≫ e.hom) ≫ _ = _
    simpa only [Idem.inf_hom, Category.assoc] using agree

theorem range_after_range {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Ranges.range ((Ranges.range f).hom ≫ g) = Ranges.range (f ≫ g) := by
  apply le_antisymm
  · apply Ranges.least
    have h := Ranges.agreement f (g ≫ (Ranges.range (f ≫ g)).hom) g
      (by simpa only [Category.assoc] using Ranges.receives (f ≫ g))
    simpa only [Category.assoc] using h
  · have h := Ranges.precomp_le f ((Ranges.range f).hom ≫ g)
    simpa only [← Category.assoc, Ranges.receives] using h

/-- The range operation of Cockett, Guo and Hofstra obtained from range agreement. -/
def ofAgreement : RangeOperation C where
  range := Ranges.range
  receives := Ranges.receives
  restrict_range f e := congrArg Idem.hom (range_comp_restriction f e)
  range_comp := range_after_range

end CategoricalEssentialIncompleteness.V46.RangeOperation
