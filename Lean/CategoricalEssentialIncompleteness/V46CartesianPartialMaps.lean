/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PartialSliceSpanPullback
public import CategoricalEssentialIncompleteness.V46MonicPartialSliceComparison

/-! # Cartesian naturality on monic spans

A cartesian natural transformation commutes with partial inverses of
monomorphisms. When its components are monic their partial inverses
are natural on all spans as well.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w u z
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
namespace CategoricalEssentialIncompleteness.V46.PartialMaps
variable {D : Type u} [Category.{v} D] [HasPullbacks D]

theorem inverseMono_congr {X Y : Par D} {m n : X.obj ⟶ Y.obj} [Mono m] [Mono n] (h : m = n) :
    inverseMono (X := X) (Y := Y) m = inverseMono n := by subst n; rfl

theorem inverseMono_comp {A B C : Par D} (f : A.obj ⟶ B.obj) (g : B.obj ⟶ C.obj) [Mono f] [Mono g] :
    inverseMono (X := A) (Y := C) (f ≫ g) = inverseMono g ≫ inverseMono f := by
  symm
  apply ofSpan_eq_of_iso
  refine CategoryTheory.Span.mkIso (asIso (pullback.snd (𝟙 B.obj) f)) ?_ ?_
  · change pullback.snd _ _ ≫ f ≫ g = pullback.fst (𝟙 B.obj) f ≫ g
    rw [← Category.assoc, ← pullback.condition, Category.comp_id]
  · rfl

theorem inverseMono_pullback {A B C E : Par D} (m : A.obj ⟶ B.obj) (f : A.obj ⟶ C.obj)
    (g : B.obj ⟶ E.obj) (n : C.obj ⟶ E.obj) [Mono m] [Mono n] (sq : IsPullback m f g n) :
    inverseMono (X := A) (Y := B) m ≫ ofTotal (Y := C) f =
      ofTotal (Y := E) g ≫ inverseMono n := by
  let s : Raw B C := ⟨A.obj, m, f, inferInstanceAs (Mono m), trivial⟩
  change inverseMono m ≫ ofTotal f = ofSpan (Raw.total g ≫ Raw.monoInverse n)
  rw [← ofSpan_factorization s]
  apply ofSpan_eq_of_iso
  refine CategoryTheory.Span.mkIso sq.isoPullback ?_ ?_
  · change sq.isoPullback.hom ≫ pullback.fst g n ≫ 𝟙 _ = m
    simp
  · change sq.isoPullback.hom ≫ pullback.snd g n ≫ 𝟙 _ = f
    simp

variable {E : Type z} [Category.{w} E] [HasPullbacks E]
    {F G : D ⥤ E} [F.PreservesMonomorphisms] [G.PreservesMonomorphisms]
variable (α : F ⟶ G)
variable (sq : ∀ {X Y : D} (f : X ⟶ Y), IsPullback (F.map f) (α.app X) (α.app Y) (G.map f))

include sq in
theorem cartesian_span_naturality {X Y : Par D} (s : Raw X Y) :
    ofSpan (rawMap F s) ≫ ofTotal (α.app Y.obj) = ofTotal (α.app X.obj) ≫ ofSpan (rawMap G s) := by
  rw [ofSpan_factorization (rawMap F s), ofSpan_factorization (rawMap G s)]
  change (inverseMono (F.map s.l) ≫ ofTotal (F.map s.r)) ≫ ofTotal (α.app Y.obj) =
    ofTotal (α.app X.obj) ≫ inverseMono (G.map s.l) ≫ ofTotal (G.map s.r)
  erw [Category.assoc, ← ofTotal_comp, α.naturality s.r, ofTotal_comp, ← Category.assoc,
    inverseMono_pullback _ _ _ _ (sq s.l), Category.assoc]
  rfl

include sq in
theorem cartesian_inverse_span_naturality [∀ X, Mono (α.app X)] {X Y : Par D} (s : Raw X Y) :
    ofSpan (rawMap G s) ≫ inverseMono (α.app Y.obj) = inverseMono (α.app X.obj) ≫ ofSpan (rawMap F s) := by
  rw [ofSpan_factorization (rawMap G s), ofSpan_factorization (rawMap F s)]
  change (inverseMono (G.map s.l) ≫ ofTotal (G.map s.r)) ≫ inverseMono (α.app Y.obj) =
    inverseMono (α.app X.obj) ≫ inverseMono (F.map s.l) ≫ ofTotal (F.map s.r)
  erw [Category.assoc, ← inverseMono_pullback _ _ _ _ (sq s.r).flip, ← Category.assoc,
    ← inverseMono_comp, inverseMono_congr (α.naturality s.l).symm, inverseMono_comp, Category.assoc]
  rfl

end CategoricalEssentialIncompleteness.V46.PartialMaps
