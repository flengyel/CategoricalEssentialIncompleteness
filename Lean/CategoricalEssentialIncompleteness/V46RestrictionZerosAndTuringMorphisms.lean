/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.RestrictionIdempotents
public import PCats.DomSemilattice
public import PCats.Recursion

/-! # Restriction zeros and the transport of Turing morphisms

Under the restriction-zero law, the product with a zero morphism has empty
domain. The parameter, input and output of a Turing morphism can be carried
to a single object along three independently specified isomorphisms. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.PCategoryStruct
open CategoryTheory.PCategory CategoryTheory.RecursionCategory

universe v u
namespace CategoricalEssentialIncompleteness.LocalConnectedness

variable {C : Type u} [Category.{v} C] [PCategoryStruct C] [PCategory C]

section Zero
variable [HasZeroMorphisms C]

theorem restrictionZero_of_prodominical [Prodominical C] : RestrictionZero C :=
  ⟨DomSemilattice.rst_zero⟩

private theorem zero_of_empty_restriction {X Y : C} (f : X ⟶ Y) (h : PCategoryStruct.rst f = 0) :
    f = 0 := by
  have hf := RestrictionCategory.rst_comp_self f
  change PCategoryStruct.rst f ≫ f = f at hf
  rw [h,zero_comp] at hf
  exact hf.symm

variable [RestrictionZero C]

theorem prodominical_of_restrictionZero : Prodominical C where
  nearProd_zero_right {A B X Y} f := by
    apply zero_of_empty_restriction
    rw [nearProd_eq_partialPairing,rst_partialPairing,comp_zero]
    rw [show PCategoryStruct.rst (0 : nearProd A X ⟶ Y) = 0 from RestrictionZero.restrict_zero (nearProd A X) Y,comp_zero]
  nearProd_zero_left {A B X Y} f := by
    apply zero_of_empty_restriction
    rw [nearProd_eq_partialPairing,rst_partialPairing,comp_zero]
    rw [show PCategoryStruct.rst (0 : nearProd X A ⟶ Y) = 0 from RestrictionZero.restrict_zero (nearProd X A) Y,zero_comp]

end Zero

/-- Transport three possibly different objects W, X and Y to the specified U.
The total parameter for a transported problem is the old parameter followed
by the given isomorphism from W to U. -/
theorem transport_turing_to_one_object {W X Y U : C} (w : W ≅ U) (x : X ≅ U) (y : Y ≅ U)
    (τ : nearProd W X ⟶ Y) (hτ : IsTuringMorphism τ) :
    IsTuringMorphism (nearProd_map w.inv x.inv ≫ τ ≫ y.hom) := by
  intro V φ
  obtain ⟨g,hg,hcode⟩ := hτ V (nearProd_map (𝟙 V) x.hom ≫ φ ≫ y.inv)
  refine ⟨g ≫ w.hom,RestrictionCategory.isTotal_comp hg (iso_total w),?_⟩
  have he : nearProd_map (g ≫ w.hom) (𝟙 U) ≫ nearProd_map w.inv x.inv =
      nearProd_map (𝟙 V) x.inv ≫ nearProd_map g (𝟙 X) := by
    simp only [nearProd_comp,Category.assoc,Iso.hom_inv_id,Category.comp_id,Category.id_comp]
  rw [← Category.assoc, he, Category.assoc, ← Category.assoc (nearProd_map g _), hcode]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [← Category.assoc, nearProd_comp, Iso.inv_hom_id, Category.id_comp, nearProd_id, Category.id_comp]

end CategoricalEssentialIncompleteness.LocalConnectedness
