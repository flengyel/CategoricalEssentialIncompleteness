/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MonicSpanValues
public import CategoricalEssentialIncompleteness.V46SplitRangeFactorization

/-!
# Restriction idempotents and represented subobjects

In §2.1, a restriction monomorphism is a total morphism admitting a partial inverse.
In a split restriction category, splitting an idempotent on `X` represents a subobject
of `X` in the total category. These subobjects inherit the factorization order.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u
open CategoryTheory CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness

namespace CategoricalEssentialIncompleteness.V46.RestrictionSubobjects

open RangeOperation (restrictionMonics restrictionMonics_mono restrictionMonics_respectsIso
  splitter_restriction)

variable {C : Type u} [Category.{v} C] [RestrictionCategory C]

/-- The subobjects of `X` represented by restriction monomorphisms (§2.1). -/
abbrev Represented (X : Tot C) := {A : Subobject X // restrictionMonics A.arrow}

namespace Represented

variable {X Y : Tot C}

theorem restrictionMonics_mk_iff (m : Y ⟶ X) [Mono m] :
    restrictionMonics (Subobject.mk m).arrow ↔ restrictionMonics m := by
  let := restrictionMonics_respectsIso (C := C)
  rw [← Subobject.underlyingIso_hom_comp_eq_mk m]
  exact MorphismProperty.cancel_left_of_respectsIso _ _ _

/-- The subobject represented by the restriction monomorphism `m : Y ⟶ X`. -/
def ofHom (m : Y ⟶ X) (hm : restrictionMonics m) : Represented X := by
  letI := restrictionMonics_mono hm
  exact ⟨Subobject.mk m, (restrictionMonics_mk_iff m).mpr hm⟩

/-- The restriction idempotent of the partial inverse of the inclusion of `A`. -/
def domain (A : Represented X) : Idem X.obj := Idem.ofRestrict A.property.choose

theorem domain_hom (A : Represented X) (r : X.obj ⟶ (A.val : Tot C).obj)
    (hmr : A.val.arrow.hom ≫ r = 𝟙 _) (hrm : r ≫ A.val.arrow.hom = rst r) :
    (domain A).hom = r ≫ A.val.arrow.hom := by
  have hr := MonicSpanValues.partial_inverse_unique A.val.arrow.hom A.property.choose r
    A.property.choose_spec.1 A.property.choose_spec.2 hmr hrm
  change rst A.property.choose = _
  rw [hr, hrm]

private theorem inclusion_domain (A : Represented X) :
    A.val.arrow.hom ≫ (domain A).hom = A.val.arrow.hom := by
  rw [domain_hom A _ A.property.choose_spec.1 A.property.choose_spec.2,
    ← Category.assoc, A.property.choose_spec.1, Category.id_comp]

private theorem domain_le_iff_fixed (A : Represented X) (e : Idem X.obj) :
    domain A ≤ e ↔ A.val.arrow.hom ≫ e.hom = A.val.arrow.hom := by
  constructor
  · intro h
    calc
      _ = (A.val.arrow.hom ≫ (domain A).hom) ≫ e.hom := by rw [inclusion_domain]
      _ = A.val.arrow.hom := by rw [Category.assoc, Idem.le_def.mp h, inclusion_domain]
  · intro h
    apply Idem.le_def.mpr
    rw [domain_hom A _ A.property.choose_spec.1 A.property.choose_spec.2, Category.assoc, h]

theorem domain_le_iff (A B : Represented X) : domain A ≤ domain B ↔ A ≤ B := by
  rw [domain_le_iff_fixed]
  constructor
  · intro h
    let k := A.val.arrow.hom ≫ B.property.choose
    have factor : k ≫ B.val.arrow.hom = A.val.arrow.hom := by
      simpa only [k, Category.assoc, ← domain_hom B _ B.property.choose_spec.1
        B.property.choose_spec.2] using h
    have total : isTotal k :=
      total_of_comp_total k B.val.arrow.hom (by rw [factor]; exact A.val.arrow.property)
    exact Subobject.le_of_comm (⟨k, total⟩ : (A.val : Tot C) ⟶ (B.val : Tot C))
      (WideSubcategory.hom_ext _ factor)
  · intro h
    have factor : (Subobject.ofLE A.val B.val h).hom ≫ B.val.arrow.hom = A.val.arrow.hom :=
      congrArg (fun f => f.hom) (Subobject.ofLE_arrow h)
    rw [← factor, Category.assoc, inclusion_domain]

theorem domain_of_splitting (e : Idem X.obj) (m : Y ⟶ X) (r : X.obj ⟶ Y.obj)
    (hm : restrictionMonics m) (hmr : m.hom ≫ r = 𝟙 _) (hrm : r ≫ m.hom = e.hom) :
    domain (ofHom m hm) = e := by
  let := restrictionMonics_mono hm
  let A := ofHom m hm
  let i := Subobject.underlyingIso m
  have hi : i.hom.hom ≫ m.hom = A.val.arrow.hom :=
    congrArg (fun f => f.hom) (Subobject.underlyingIso_hom_comp_eq_mk m)
  have hi' : i.inv.hom ≫ A.val.arrow.hom = m.hom :=
    congrArg (fun f => f.hom) (Subobject.underlyingIso_arrow m)
  have hmfix : m.hom ≫ e.hom = m.hom := by rw [← hrm, ← Category.assoc, hmr, Category.id_comp]
  change domain A = e
  apply le_antisymm
  · apply (domain_le_iff_fixed A e).mpr
    rw [← hi, Category.assoc, hmfix]
  · have hfix : m.hom ≫ (domain A).hom = m.hom := by
      rw [← hi', Category.assoc, inclusion_domain]
    exact Idem.le_def.mpr (by rw [← hrm, Category.assoc, hfix])

theorem domain_surjective [Splits C] : Function.Surjective (domain (X := X)) := by
  intro e
  obtain ⟨Z, m, r, ht, hmr, hrm⟩ := Splits.splitting e
  let j : (⟨Z⟩ : Tot C) ⟶ X := ⟨m, ht⟩
  have hj : restrictionMonics j := ⟨r, hmr, hrm.trans (splitter_restriction ht hrm).symm⟩
  exact ⟨ofHom j hj, domain_of_splitting e j r hj hmr hrm⟩

/-- All subobjects of `X` are represented precisely when every monomorphism into `X` in
the total category admits a partial inverse in `C`. -/
theorem surjective_val_iff (X : Tot C) :
    Function.Surjective (Subtype.val : Represented X → Subobject X) ↔
      ∀ {Y : Tot C} (m : Y ⟶ X) [Mono m], restrictionMonics m := by
  constructor
  · intro h Y m _
    obtain ⟨A, hA⟩ := h (Subobject.mk m)
    exact (restrictionMonics_mk_iff m).mp (hA ▸ A.property)
  · intro h A
    exact ⟨⟨A, h A.arrow⟩, rfl⟩

end Represented

/-- Splitting gives an order isomorphism from the restriction idempotents on `X` to
the subobjects of `X` represented by restriction monomorphisms (§2.1). -/
def representedOrderIso [Splits C] (X : Tot C) : Idem X.obj ≃o Represented X :=
  OrderIso.symm
    { toEquiv := Equiv.ofBijective Represented.domain
        ⟨fun A B h => le_antisymm ((Represented.domain_le_iff A B).mp h.le)
          ((Represented.domain_le_iff B A).mp h.ge), Represented.domain_surjective⟩
      map_rel_iff' := Represented.domain_le_iff _ _ }

@[simp] theorem representedOrderIso_symm_apply [Splits C] {X : Tot C} (A : Represented X) :
    (representedOrderIso X).symm A = Represented.domain A := rfl

/-- A splitting of `e` with inclusion `m` represents the image of `e` under the isomorphism. -/
theorem representedOrderIso_of_splitting [Splits C] {X Y : Tot C} (e : Idem X.obj)
    (m : Y ⟶ X) (r : X.obj ⟶ Y.obj) (hmr : m.hom ≫ r = 𝟙 _) (hrm : r ≫ m.hom = e.hom) :
    representedOrderIso X e =
      Represented.ofHom m ⟨r, hmr, hrm.trans (splitter_restriction m.property hrm).symm⟩ := by
  apply (representedOrderIso X).symm.injective
  rw [OrderIso.symm_apply_apply, representedOrderIso_symm_apply]
  exact (Represented.domain_of_splitting e m r _ hmr hrm).symm

/-- Splittings represent every subobject of `X` exactly when each monomorphism into `X` in
the total category has a partial inverse. -/
theorem representedOrderIso_surjective_iff [Splits C] (X : Tot C) :
    Function.Surjective (fun e : Idem X.obj => (representedOrderIso X e).val) ↔
      ∀ {Y : Tot C} (m : Y ⟶ X) [Mono m], restrictionMonics m :=
  ((representedOrderIso X).toEquiv.surjective_comp Subtype.val).trans
    (Represented.surjective_val_iff X)

end CategoricalEssentialIncompleteness.V46.RestrictionSubobjects
