/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46RepresentedSubobjects

/-! # The subobject correspondence of §2.1 -/

@[expose] public section

noncomputable section

universe v u
open CategoryTheory CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.V46
open RestrictionSubobjects

variable {C : Type u} [Category.{v} C] [RestrictionCategory C] [Splits C]
variable {X Y : Tot C}

example (X : Tot C) : Idem X.obj ≃o
    {A : Subobject X // ∃ r : X.obj ⟶ (A : Tot C).obj,
      A.arrow.hom ≫ r = 𝟙 _ ∧ r ≫ A.arrow.hom = rst r} :=
  representedOrderIso X

example (e : Idem X.obj) (m : Y ⟶ X) [Mono m] (r : X.obj ⟶ Y.obj)
    (hmr : m.hom ≫ r = 𝟙 Y.obj) (hrm : r ≫ m.hom = e.hom) :
    (representedOrderIso X e).val = Subobject.mk m :=
  congrArg Subtype.val (representedOrderIso_of_splitting e m r hmr hrm)

example (A : Represented X) (r : X.obj ⟶ (A.val : Tot C).obj)
    (hmr : A.val.arrow.hom ≫ r = 𝟙 _) (hrm : r ≫ A.val.arrow.hom = rst r) :
    ((representedOrderIso X).symm A).hom = r ≫ A.val.arrow.hom :=
  Represented.domain_hom A r hmr hrm

example (A B : Represented X) (s : X.obj ⟶ (B.val : Tot C).obj)
    (hns : B.val.arrow.hom ≫ s = 𝟙 _) :
    (representedOrderIso X).symm A ≤ (representedOrderIso X).symm B ↔
      ∃ k : (A.val : Tot C) ⟶ (B.val : Tot C),
        k.hom = A.val.arrow.hom ≫ s ∧ k ≫ B.val.arrow = A.val.arrow := by
  rw [representedOrderIso_symm_apply, representedOrderIso_symm_apply, Represented.domain_le_iff]
  constructor
  · intro h
    let k := Subobject.ofLE A.val B.val h
    have hk : k ≫ B.val.arrow = A.val.arrow := Subobject.ofLE_arrow h
    have fac : k.hom ≫ B.val.arrow.hom = A.val.arrow.hom := congrArg (fun f => f.hom) hk
    exact ⟨k, by rw [← fac, Category.assoc, hns, Category.comp_id], hk⟩
  · rintro ⟨k, _, hk⟩
    exact Subobject.le_of_comm k hk

example (X : Tot C) :
    (∀ A : Subobject X, ∃ e : Idem X.obj, (representedOrderIso X e).val = A) ↔
      ∀ {Y : Tot C} (m : Y ⟶ X) [Mono m], ∃ r : X.obj ⟶ Y.obj,
        m.hom ≫ r = 𝟙 Y.obj ∧ r ≫ m.hom = rst r :=
  representedOrderIso_surjective_iff X

#print axioms RestrictionSubobjects.representedOrderIso
#print axioms RestrictionSubobjects.representedOrderIso_of_splitting
#print axioms RestrictionSubobjects.Represented.domain_hom
#print axioms RestrictionSubobjects.Represented.domain_le_iff
#print axioms RestrictionSubobjects.representedOrderIso_surjective_iff
