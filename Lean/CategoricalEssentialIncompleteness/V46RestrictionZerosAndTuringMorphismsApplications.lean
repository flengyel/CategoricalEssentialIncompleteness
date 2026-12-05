/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46RestrictionZerosAndTuringMorphisms

/-! # Applications of restriction zeros and the transport of Turing morphisms -/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.PCategoryStruct
open CategoryTheory.PCategory CategoryTheory.RecursionCategory
universe v u
namespace CategoricalEssentialIncompleteness.LocalConnectedness

variable {C : Type u} [Category.{v} C] [PCategoryStruct C] [PCategory C]

example {W X Y U : C} (w : W ≅ U) (x : X ≅ U) (y : Y ≅ U)
    (τ : nearProd W X ⟶ Y) (hτ : IsTuringMorphism τ) :
    IsTuringMorphism (nearProd_map w.inv x.inv ≫ τ ≫ y.hom) :=
  transport_turing_to_one_object (w := w) (x := x) (y := y) (τ := τ) (hτ := hτ)

end CategoricalEssentialIncompleteness.LocalConnectedness

open CategoricalEssentialIncompleteness.LocalConnectedness
#print axioms restrictionZero_of_prodominical
#print axioms prodominical_of_restrictionZero
#print axioms transport_turing_to_one_object
