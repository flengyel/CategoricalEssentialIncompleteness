/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46EnumerableCarrierEnumeration

/-! # The two numerical morphisms of bases in §5.2

Inverse search induces an equivalence on partial-map slices. The partial
identity of the enumerable set represents its inclusion in the ambient
numerical carrier.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.EnumerableCarrierEnumeration
open ClassicalPrograms

variable (A : Set ℕ) (hA : REPred (· ∈ A))

def carrierInclusion : (⟨ceObject A hA⟩ : TotalSplit) ⟶ ⟨parameterObject⟩ :=
  ⟨⟨(supportIdem A hA).hom, (supportIdem A hA).idem, Category.comp_id _⟩,
    SplitObject.Hom.ext (supportIdem A hA).restriction⟩

instance : Mono (carrierInclusion A hA) where
  right_cancellation {Y} f g h := by
    apply WideSubcategory.hom_ext
    apply SplitObject.Hom.ext
    exact f.hom.target.symm.trans ((congrArg (fun k : Y ⟶ (⟨parameterObject⟩ : TotalSplit) => k.hom.hom) h).trans g.hom.target)

theorem inclusion_not_iso (proper : A ≠ Set.univ) : ¬ IsIso (carrierInclusion A hA) := by
  intro hi
  let _ := hi
  let m := carrierInclusion A hA
  have he := congrArg (fun k : (⟨parameterObject⟩ : TotalSplit) ⟶ ⟨parameterObject⟩ =>
    J.map k.hom.hom) (IsIso.inv_hom_id m)
  change J.map ((inv m).hom.hom ≫ (supportIdem A hA).hom) = J.map (𝟙 U) at he
  rw [J.map_comp, J.map_id] at he
  apply proper
  apply Set.eq_univ_of_forall
  intro n
  have eq := congrFun he n
  change ((J.map (inv m).hom.hom) n).bind (supportIdentity A) = Part.some n at eq
  have hn : n ∈ ((J.map (inv m).hom.hom) n).bind (supportIdentity A) := eq ▸ Part.mem_some n
  obtain ⟨k, _, hk⟩ := Part.mem_bind_iff.mp hn
  obtain ⟨ha, rfl⟩ := (mem_supportIdentity A k n).mp hk
  exact ha

theorem identity_family_omitted (proper : A ≠ Set.univ) :
    ¬ (MonicPartialSliceComparison.postcompose (carrierInclusion A hA)).essImage
      (⟨Over.mk (𝟙 (⟨parameterObject⟩ : TotalSplit))⟩ : PartialMaps.Par _) :=
  MonicPartialSliceComparison.identity_not_in_essImage _ (inclusion_not_iso A hA proper)

/-- Postcomposition with the inverse enumeration is the forward functor
from partial maps over the enumerable carrier to partial maps over the numerical object. -/
theorem inverse_enumeration_equivalence (infinite : A.Infinite) :
    ∃ (e : ℕ → ℕ) (r : ℕ → Part ℕ) (j : parameterObject ≅ ceObject A hA),
      Computable e ∧ Function.Injective e ∧ Set.range e = A ∧ Partrec r ∧
      (∀ x, (r x).Dom ↔ x ∈ A) ∧ J.map j.inv.hom = r ∧
      J.map j.hom.hom = (fun n => Part.some (e n)) ∧
      ∃ E : PartialMaps.Par (Over (⟨ceObject A hA⟩ : TotalSplit)) ≌
            PartialMaps.Par (Over (⟨parameterObject⟩ : TotalSplit)),
        E.functor = MonicPartialSliceComparison.postcompose (totalSplitIso j).inv := by
  obtain ⟨e, r, he, hi, hr, hp, hd, _, _, j, hj, hj', _⟩ := infinite_enumerable_carrier A hA infinite
  exact ⟨e, r, j, he, hi, hr, hp, hd, hj', hj, partialSliceEquivalence (totalSplitIso j).symm, rfl⟩

end CategoricalEssentialIncompleteness.V46.EnumerableCarrierEnumeration
