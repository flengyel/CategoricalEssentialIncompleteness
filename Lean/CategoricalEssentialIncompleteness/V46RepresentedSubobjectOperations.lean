/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46RepresentedSubobjects
public import CategoricalEssentialIncompleteness.SubobjectPredicates
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# The theorem and refutation subobjects of §4.1

Splitting restriction idempotents gives an order embedding into all subobjects of the
total category. It preserves intersections, total inverse images and the empty subobject.
The join of two represented subobjects lies below the subobject of their restriction join.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness

namespace CategoricalEssentialIncompleteness.V46.RestrictionSubobjects

variable {C : Type u} [Category.{v} C] [RestrictionCategory C] [Splits C]
variable {X Y : Tot C}

/-- The ordinary subobject of the total category represented by a restriction idempotent. -/
def splittingSubobject (X : Tot C) : Idem X.obj ↪o Subobject X :=
  (representedOrderIso X).toOrderEmbedding.trans (OrderEmbedding.subtype _)

theorem splittingSubobject_factors_iff (e : Idem X.obj) (f : Y ⟶ X) :
    (splittingSubobject X e).Factors f ↔ f.hom ≫ e.hom = f.hom := by
  let A := representedOrderIso X e
  have hd : Represented.domain A = e := (representedOrderIso X).symm_apply_apply e
  have split : A.property.choose ≫ A.val.arrow.hom = e.hom :=
    (Represented.domain_hom A _ A.property.choose_spec.1 A.property.choose_spec.2).symm.trans
      (congrArg Idem.hom hd)
  change A.val.Factors f ↔ _
  constructor
  · intro hf
    have fac := congrArg (fun k : Y ⟶ X => k.hom) (A.val.factorThru_arrow f hf)
    change (A.val.factorThru f hf).hom ≫ A.val.arrow.hom = f.hom at fac
    have fix : A.val.arrow.hom ≫ e.hom = A.val.arrow.hom := by
      rw [← split, ← Category.assoc, A.property.choose_spec.1, Category.id_comp]
    rw [← fac, Category.assoc, fix]
  · intro hf
    have fac : (f.hom ≫ A.property.choose) ≫ A.val.arrow.hom = f.hom := by
      rw [Category.assoc, split, hf]
    exact (Subobject.factors_iff _ _).mpr
      ⟨⟨_, total_of_comp_total _ _ (by rw [fac]; exact f.property)⟩,
        WideSubcategory.hom_ext _ fac⟩

private theorem factors_iff_pull_top (e : Idem X.obj) (f : Y ⟶ X) :
    (splittingSubobject X e).Factors f ↔ Idem.pull f.hom e = ⊤ := by
  rw [splittingSubobject_factors_iff]
  constructor
  · intro h
    apply Idem.ext
    rw [Idem.pull_hom, h, Idem.top_hom]
    exact f.property
  · intro h
    rw [← Idem.pull_commute, h, Idem.top_hom, Category.id_comp]

omit [Splits C] in
private theorem subobject_ext_factors {P Q : Subobject X}
    (h : ∀ {W : Tot C} (f : W ⟶ X), P.Factors f ↔ Q.Factors f) : P = Q :=
  le_antisymm (Subobject.le_of_factors ((h _).mp P.factors_self))
    (Subobject.le_of_factors ((h _).mpr Q.factors_self))

theorem splittingSubobject_top (X : Tot C) : splittingSubobject X ⊤ = ⊤ := by
  apply top_unique
  apply Subobject.le_of_factors
  rw [splittingSubobject_factors_iff, Idem.top_hom, Category.comp_id]

theorem splittingSubobject_pull [HasPullbacks (Tot C)] (f : X ⟶ Y) (e : Idem Y.obj) :
    splittingSubobject X (Idem.pull f.hom e) =
      (Subobject.pullback f).obj (splittingSubobject Y e) := by
  apply subobject_ext_factors
  intro W g
  rw [pullback_factors_iff, factors_iff_pull_top, factors_iff_pull_top, ← Idem.pull_comp]
  rfl

theorem splittingSubobject_inf [HasPullbacks (Tot C)] (a b : Idem X.obj) :
    splittingSubobject X (a ⊓ b) = splittingSubobject X a ⊓ splittingSubobject X b := by
  apply subobject_ext_factors
  intro W f
  rw [Subobject.inf_factors, factors_iff_pull_top, factors_iff_pull_top, factors_iff_pull_top,
    Idem.pull_inf, inf_eq_top_iff]

theorem splittingSubobject_bot [HasZeroMorphisms C] [RestrictionZero C]
    [HasInitial (Tot C)] [InitialMonoClass (Tot C)] (X : Tot C) : splittingSubobject X ⊥ = ⊥ := by
  apply bot_unique
  let A := splittingSubobject X ⊥
  let B : Subobject X := ⊥
  have empty : A.arrow.hom = 0 := by
    have h := (splittingSubobject_factors_iff (⊥ : Idem X.obj) A.arrow).mp A.factors_self
    simpa only [Idem.bot_hom, comp_zero] using h.symm
  have fac : (0 : (A : Tot C).obj ⟶ (B : Tot C).obj) ≫ B.arrow.hom = A.arrow.hom := by
    rw [zero_comp, empty]
  exact Subobject.le_of_comm (⟨0, total_of_comp_total _ _ (by rw [fac]; exact A.arrow.property)⟩ :
    (A : Tot C) ⟶ (B : Tot C)) (WideSubcategory.hom_ext _ fac)

/-- A theory and its refutation are disjoint precisely when the product of their
restriction idempotents is zero. -/
theorem theory_subobject_disjoint_iff [HasZeroMorphisms C] [RestrictionZero C]
    [HasInitial (Tot C)] [InitialMonoClass (Tot C)] [HasPullbacks (Tot C)]
    (ν : X ⟶ X) (t : Idem X.obj) :
    splittingSubobject X t ⊓ (Subobject.pullback ν).obj (splittingSubobject X t) = ⊥ ↔
      t ⊓ Idem.pull ν.hom t = ⊥ := by
  rw [← splittingSubobject_pull, ← splittingSubobject_inf, ← splittingSubobject_bot X]
  exact (splittingSubobject X).injective.eq_iff

variable [BinaryJoins C] [Regular (Tot C)] [FinitaryExtensive (Tot C)]

theorem sup_le_splittingSubobject_sup (a b : Idem X.obj) :
    splittingSubobject X a ⊔ splittingSubobject X b ≤ splittingSubobject X (a ⊔ b) :=
  (splittingSubobject X).monotone.le_map_sup a b

/-- Completeness of the ordinary subobject implies that the restriction join is the identity. -/
theorem restriction_sup_eq_top_of_subobject_sup_eq_top {a b : Idem X.obj}
    (h : splittingSubobject X a ⊔ splittingSubobject X b = ⊤) : a ⊔ b = ⊤ := by
  apply (splittingSubobject X).injective
  rw [splittingSubobject_top]
  exact top_unique (h ▸ sup_le_splittingSubobject_sup a b)

/-- The restriction-domain conclusion of Theorem 4.2 implies incompleteness in the
ordinary subobject order on sentences. -/
theorem theory_subobject_sup_ne_top (ν : X ⟶ X) (t : Idem X.obj)
    (h : t ⊔ Idem.pull ν.hom t ≠ ⊤) :
    splittingSubobject X t ⊔ (Subobject.pullback ν).obj (splittingSubobject X t) ≠ ⊤ := by
  rw [← splittingSubobject_pull]
  exact fun hc => h (restriction_sup_eq_top_of_subobject_sup_eq_top hc)

theorem splittingSubobject_sup_of_mono_inverses
    (hm : ∀ {Y : Tot C} (m : Y ⟶ X) [Mono m], RangeOperation.restrictionMonics m)
    (a b : Idem X.obj) :
    splittingSubobject X (a ⊔ b) = splittingSubobject X a ⊔ splittingSubobject X b :=
  (OrderIso.ofSurjective (splittingSubobject X)
    ((representedOrderIso_surjective_iff X).mpr hm)).map_sup a b

end CategoricalEssentialIncompleteness.V46.RestrictionSubobjects
