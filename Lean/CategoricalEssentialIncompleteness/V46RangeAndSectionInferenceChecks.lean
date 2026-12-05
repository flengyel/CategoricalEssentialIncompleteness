/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46RangeAgreement
public import CategoricalEssentialIncompleteness.V46SectionsOfPartialFunctions
public import CategoricalEssentialIncompleteness.V46DominicalDomainUnions
public import CategoricalEssentialIncompleteness.V46PartialMapTotalIsomorphism
public import CategoricalEssentialIncompleteness.V46RealizedObjectSetsIsomorphism

/-! # Range, section and total-category identities -/

@[expose] public section

universe u v

section

open CategoryTheory CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.V46

namespace CategoricalEssentialIncompleteness.V46.RangeOperation

variable {C : Type u} [Category.{v} C] [RestrictionCategory C] [Ranges C]

example {X Y : C} (f : X ⟶ Y) (e : Idem Y) :
    Ranges.range (f ≫ e.hom) = Ranges.range f ⊓ e :=
  range_comp_restriction f e

example {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Ranges.range ((Ranges.range f).hom ≫ g) = Ranges.range (f ≫ g) :=
  range_after_range f g

example : RangeOperation C := ofAgreement

example {X Y : C} (f : X ⟶ Y) : (ofAgreement (C := C)).range f = Ranges.range f := rfl

#print axioms range_comp_restriction
#print axioms range_after_range
#print axioms ofAgreement

end CategoricalEssentialIncompleteness.V46.RangeOperation

end

section

open CategoryTheory CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions

namespace CategoricalEssentialIncompleteness.V46.PartialFunctionSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Pfn.{u}}

example (p : X ⟶ Y) (s : Y ⟶ X) : SectionOf p s ↔
    (∀ y, (∃ x, x ∈ s y) ↔ ∃ x, y ∈ p x) ∧ (∀ y x, x ∈ s y → y ∈ p x) :=
  section_iff_preimages p s

example (p : X ⟶ Y) (hp : PartialMono p) (s : Y ⟶ X) (hs : SectionOf p s)
    (x : X) (y : Y) : x ∈ s y ↔ y ∈ p x :=
  section_mem_iff_of_partialMono p hp s hs x y

example (p : X ⟶ Y) (hp : PartialMono p) :
    ∃! s : Y ⟶ X, SectionOf p s :=
  existsUnique_section_of_partialMono p hp

#print axioms section_iff_preimages
#print axioms partialMono_injective_on_domain
#print axioms section_mem_iff_of_partialMono
#print axioms section_unique_of_partialMono
#print axioms existsUnique_section_of_partialMono

end CategoricalEssentialIncompleteness.V46.PartialFunctionSections

end

section

open CategoryTheory CategoryTheory.RestrictionCategory
open CategoryTheory.PCategoryStruct CategoryTheory.CoprodStruct CategoryTheory.HasCoproducts
open CategoryTheory.Limits CategoricalEssentialIncompleteness.LocalConnectedness

namespace CategoricalEssentialIncompleteness.V46.DominicalDiagonal

variable {C : Type u} [Category.{v} C] [PCategoryStruct C] [PCategory C]
variable [HasZeroMorphisms C] [RestrictionZero C] [Ranges C]
variable [CoprodStruct C] [CategoryTheory.HasCoproducts C]

example {X Y : C} {a b : Idem Y}
    (cover : Complementary a b) (f : X ⟶ Y) (hf : isTotal f)
    (ha : Idem.pull f a = ⊥) (hb : Idem.pull f b = ⊥) :
    (⊤ : Idem X) = Idem.pull f (a ⊔ b) ∧
      Idem.pull f (a ⊔ b) = Idem.pull f a ⊔ Idem.pull f b ∧
      Idem.pull f a ⊔ Idem.pull f b = ⊥ :=
  top_eq_pull_union_of_empty_inverse_images cover f hf ha hb

#print axioms pull_union_of_empty_inverse_images
#print axioms top_eq_pull_union_of_empty_inverse_images

end CategoricalEssentialIncompleteness.V46.DominicalDiagonal

end

section

open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46.PartialMaps

namespace CategoricalEssentialIncompleteness.V46.PartialMaps

variable {D : Type u} [Category.{v} D] [HasPullbacks D]

example : toTotal (D := D) ⋙ fromTotal = 𝟭 D :=
  toTotal_comp_fromTotal (D := D)

example : fromTotal (D := D) ⋙ toTotal = 𝟭 (Tot D) :=
  fromTotal_comp_toTotal (D := D)

noncomputable example (E : Type u) [Category.{max u v} E] [HasPullbacks E] :
    Cat.of E ≅ Cat.of (Tot E) := totalCategoryIso E

#print axioms fromTotal
#print axioms toTotal_comp_fromTotal
#print axioms fromTotal_comp_toTotal
#print axioms totalCategoryIso

end CategoricalEssentialIncompleteness.V46.PartialMaps

end

section

open CategoryTheory FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition.TypedProgramCategory FailureOfComposition.UniformIndexQuotient
open CategoricalEssentialIncompleteness.V46
open CategoricalEssentialIncompleteness.V46.RealizedObjectSets

namespace CategoricalEssentialIncompleteness.V46.RealizedObjectSets

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]

example : realizationFunctor T ⋙ termFunctor T = 𝟭 _ :=
  realization_comp_term T

example : termFunctor T ⋙ realizationFunctor T = 𝟭 _ :=
  term_comp_realization T

#print axioms realization_comp_term
#print axioms term_comp_realization

end CategoricalEssentialIncompleteness.V46.RealizedObjectSets

end
