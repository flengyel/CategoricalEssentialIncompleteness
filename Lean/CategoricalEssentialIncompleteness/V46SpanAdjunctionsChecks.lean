/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SpanAdjunctions
public import CategoricalEssentialIncompleteness.V46EnumerableCarrierInclusion

/-! # The adjunctions and the numerical example in §5.2 -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.V46
open MonicPartialSliceComparison
universe v u

variable {D : Type u} [Category.{v} D] [HasPullbacks D] {T U : D} (i : T ⟶ U) [Mono i]

example : postcompose i ⊣ pullbackFunctor i := leftAdjunctionOfPullbacks i
example : pullbackFunctor i ⊣ postcompose i := rightAdjunctionOfPullbacks i

example (Y : PartialMaps.Par (Over U)) :
    isTotal ((rightAdjunctionOfPullbacks i).unit.app Y) ↔ ∃ g : Y.obj.left ⟶ T, g ≫ i = Y.obj.hom :=
  right_unit_total_iff i Y

#print axioms MonicPartialSliceComparison.leftAdjunctionOfPullbacks
#print axioms MonicPartialSliceComparison.rightAdjunctionOfPullbacks
#print axioms MonicPartialSliceComparison.right_unit_total_iff
#print axioms EnumerableCarrierEnumeration.inverse_enumeration_equivalence
#print axioms EnumerableCarrierEnumeration.identity_family_omitted
