/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46RepresentedSubobjectOperations
public import CategoricalEssentialIncompleteness.V46SplitSplittings

/-! # Completeness and consistency in the ordinary subobject order of §4.1 -/

@[expose] public section

noncomputable section

universe v u
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.V46
open RestrictionSubobjects

variable {R : Type u} [Category.{v} R] [RestrictionCategory R]
variable [Regular (Tot (SplitObject R))] [FinitaryExtensive (Tot (SplitObject R))]
variable {S T : Tot (SplitObject R)} (m : T ⟶ S) [Mono m] (r : S.obj ⟶ T.obj)
variable (t : Idem S.obj) (hmr : m.hom ≫ r = 𝟙 T.obj) (hrm : r ≫ m.hom = t.hom)
variable (ν : S ⟶ S)

example [HasZeroMorphisms R] [RestrictionZero R] :
    Subobject.mk m ⊓ (Subobject.pullback ν).obj (Subobject.mk m) = ⊥ ↔
      t ⊓ Idem.pull ν.hom t = ⊥ := by
  have h : splittingSubobject S t = Subobject.mk m :=
    congrArg Subtype.val (representedOrderIso_of_splitting t m r hmr hrm)
  simpa only [h] using theory_subobject_disjoint_iff ν t

example [BinaryJoins R] (h : t ⊔ Idem.pull ν.hom t ≠ ⊤) :
    Subobject.mk m ⊔ (Subobject.pullback ν).obj (Subobject.mk m) ≠ ⊤ := by
  have hs : splittingSubobject S t = Subobject.mk m :=
    congrArg Subtype.val (representedOrderIso_of_splitting t m r hmr hrm)
  simpa only [hs] using theory_subobject_sup_ne_top ν t h
