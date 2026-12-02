/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46RestrictionTerminal
public import CategoricalEssentialIncompleteness.V46SplitTuring

/-! # A terminal object in the total category of a recursion category

After Lemma 5.1, isotypicality transfers terminality to the parameter object
of a Turing morphism. Uniqueness of total parameters then identifies the
second projection with the zero morphism.
-/

@[expose] public section
noncomputable section

universe v u
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
open CategoryTheory.PCategoryStruct CategoryTheory.RecursionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness

namespace CategoricalEssentialIncompleteness.V46

open RestrictionSubobjects

/-- A terminal object in the total category of the original recursion
category forces every morphism to be zero. -/
theorem morphism_eq_zero_of_total_terminal {R : Type u} [Category.{v} R]
    [PCategoryStruct R] [PCategory R] [HasZeroMorphisms R] [Prodominical R] [Isotype R]
    [rec : PRecursionCategory R] {Z : Tot R} (hZ : IsTerminal Z) {X Y : R} (f : X ⟶ Y) :
    f = 0 := by
  obtain ⟨input⟩ := Isotype.iso rec.W rec.X
  obtain ⟨output⟩ := Isotype.iso rec.Y rec.W
  have universal := SplitTuring.retype rec.tau rec.is_turing input output
  obtain ⟨p, hp, ep⟩ := universal rec.W (p1 rec.W rec.W)
  obtain ⟨q, hq, eq⟩ := universal rec.W 0
  obtain ⟨i⟩ := Isotype.iso rec.W Z.obj
  let toZ : (⟨rec.W⟩ : Tot R) ⟶ Z := ⟨i.hom, iso_total i⟩
  let a : (⟨rec.W⟩ : Tot R) ⟶ ⟨rec.W⟩ := ⟨p, hp⟩
  let b : (⟨rec.W⟩ : Tot R) ⟶ ⟨rec.W⟩ := ⟨q, hq⟩
  have pq : p = q := (cancel_mono i.hom).mp
    (congrArg (fun k => k.hom) (hZ.hom_ext (a ≫ toZ) (b ≫ toZ)))
  rw [pq] at ep
  have projZero := ep.symm.trans eq
  have idZero : 𝟙 rec.W = 0 := by rw [← PCategory.diag_p1 rec.W, projZero, comp_zero]
  obtain ⟨j⟩ := Isotype.iso X rec.W
  have jZero : j.hom = 0 := by rw [← Category.comp_id j.hom, idZero, comp_zero]
  have xZero : 𝟙 X = 0 := by rw [← j.hom_inv_id, jZero, zero_comp]
  rw [← Category.id_comp f, xZero, zero_comp]

end CategoricalEssentialIncompleteness.V46
