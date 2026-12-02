/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46RepresentedSubobjectOperations
public import CategoricalEssentialIncompleteness.V46SignedFirstOrderIncompleteness

/-! # Inverse image of restriction domains along total morphisms

Section 4.6 identifies inverse image with pullback of the corresponding
subobjects. Regular images and disjoint, pullback-stable finite coproducts
then give preservation of binary joins.
-/

@[expose] public section
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.RestrictionSubobjects
variable {C : Type u} [Category.{v} C] [RestrictionCategory C] [Splits C]
variable (m : MonoInverses C) {X Y : Tot C}

theorem splittingSubobject_domain (A : Subobject X) :
    splittingSubobject X (domain m A) = A := by
  let B : Represented X := ⟨A, m A.arrow⟩
  exact congrArg Subtype.val ((representedOrderIso X).apply_symm_apply B)

theorem domain_total_pullback [HasPullbacks (Tot C)] (f : X ⟶ Y) (A : Subobject Y) :
    domain m ((Subobject.pullback f).obj A) = Idem.pull f.hom (domain m A) := by
  apply (splittingSubobject X).injective
  rw [splittingSubobject_domain, splittingSubobject_pull, splittingSubobject_domain]

variable [Regular (Tot C)] [FinitaryExtensive (Tot C)]
theorem total_pull_join (f : X ⟶ Y) (a b : Idem Y.obj) :
    Idem.pull f.hom ((domainJoins m).join a b) =
      (domainJoins m).join (Idem.pull f.hom a) (Idem.pull f.hom b) := by
  let _ := domainJoins m
  obtain ⟨A, rfl⟩ := domain_surjective m Y a
  obtain ⟨B, rfl⟩ := domain_surjective m Y b
  change Idem.pull f.hom (orderIso m Y A ⊔ orderIso m Y B) =
    Idem.pull f.hom (domain m A) ⊔ Idem.pull f.hom (domain m B)
  rw [← (orderIso m Y).map_sup, orderIso_apply, ← domain_total_pullback,
    ← domain_total_pullback, ← domain_total_pullback, SubobjectPredicates.pullback_sup]
  exact (orderIso m X).map_sup _ _

end CategoricalEssentialIncompleteness.V46.RestrictionSubobjects
