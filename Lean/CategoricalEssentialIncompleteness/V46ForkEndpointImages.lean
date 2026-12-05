/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ForkFirstOrderApplication
public import Mathlib.CategoryTheory.Adjunction.Evaluation

/-! # Points of images in the fork

At each component of the fork in Proposition 10.8, the points of a regular image
are the ordinary set-theoretic image of the map on points.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.ForkPointImage
open ForkDerivation.Diagram
open NumericalTuples (Point)

theorem points_surjective {X Y : NumericalTuples.Object} (f : X ⟶ Y) [IsRegularEpi f] :
    Function.Surjective f.toFun := by
  let g := NumericalTuples.comparison.map f
  have : IsRegularEpi g := by dsimp [g]; infer_instance
  have hg := (EnumerableCarriers.regularEpi_iff_range_top g).mp (inferInstance : IsRegularEpi g)
  have : IsSplitEpi g := EnumerableCarriers.isSplitEpi_of_surjective _
    ((EnumerableCarriers.surjective_iff_range_top g.hom).mpr hg)
  have : IsSplitEpi f := (NumericalTuples.comparison.isSplitEpi_iff f).mp inferInstance
  exact CategoryTheory.surjective_of_epi (NumericalUnderlying.functor.map f)

theorem points_image {X Y : Object} (f : X ⟶ Y) (j : WalkingSpan) :
    Set.range ((imageSubobject f).arrow.app j).toFun = Set.range (f.app j).toFun := by
  let e := factorThruImageSubobject f
  have : IsRegularEpi e := by dsimp [e, factorThruImageSubobject]; infer_instance
  have (a b : WalkingSpan) : Finite (a ⟶ b) := Finite.of_subsingleton
  let ev := (CategoryTheory.evaluation WalkingSpan NumericalTuples.Object).obj j
  have : ev.IsLeftAdjoint := by dsimp [ev]; infer_instance
  let c := IsRegularEpi.getStruct e
  have : IsRegularEpi (ev.map e) := isRegularEpi_of_regularEpi
    { W := ev.obj c.W
      left := ev.map c.left
      right := ev.map c.right
      w := by rw [← ev.map_comp, ← ev.map_comp, c.w]
      isColimit := isColimitCoforkMapOfIsColimit ev c.w c.isColimit }
  have he := points_surjective (ev.map e)
  have fac := NatTrans.congr_app (imageSubobject_arrow_comp (f := f)) j
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, hx⟩ := he z
    exact ⟨x, by rw [← hx]; exact (congrArg (fun a => NumericalTuples.Map.toFun a x) fac).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(e.app j).toFun x, congrArg (fun a => NumericalTuples.Map.toFun a x) fac⟩

end CategoricalEssentialIncompleteness.V46.ForkPointImage
