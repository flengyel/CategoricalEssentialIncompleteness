/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46CartesianPartialMaps

/-! # Postcomposition and pullback over a monomorphism

In §5.2 the counit at a family is its pullback inclusion. The partial
inverse of the same inclusion gives the unit in the opposite adjunction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
namespace CategoricalEssentialIncompleteness.V46.MonicPartialSliceComparison
open PartialMaps
variable {D : Type u} [Category.{v} D] [HasPullbacks D] {T U : D} (i : T ⟶ U) [Mono i]
local notation "L" => Over.map i
local notation "R" => Over.pullback i
local notation "adj" => Over.mapPullbackAdj i

local instance : (Over.map i).Faithful where
  map_injective h := Over.OverMorphism.ext (congrArg (fun x => x.left) h)

local instance : (Over.map i).Full where
  map_surjective {X Y} f := by
    let v : X ⟶ Y := Over.homMk f.left ((cancel_mono i).mp
      (by rw [Category.assoc]; exact Over.w f))
    exact ⟨v, Over.OverMorphism.ext rfl⟩

local instance : (Over.map i).PreservesMonomorphisms where
  preserves f _ := by
    have : Mono ((Over.map i).map f).left := Over.mono_left_of_mono f
    exact Over.mono_of_mono_left _

local instance : PreservesLimitsOfShape WalkingCospan (Over.map i) := by
  let _ : PreservesLimitsOfShape WalkingCospan (Over.map i ⋙ Over.forget U) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (Over.forget T))
  exact preservesLimitsOfShape_of_reflects_of_preserves (Over.map i) (Over.forget U)

local instance (Y : Over U) : Mono ((adj).counit.app Y) := by
  have : Mono ((adj).counit.app Y).left := by
    simp only [Over.mapPullbackAdj_counit_app, Over.homMk_left]
    infer_instance
  exact Over.mono_of_mono_left _

omit [Mono i] in
theorem counit_cartesian {X Y : Over U} (f : X ⟶ Y) :
    IsPullback (((R) ⋙ (L)).map f) ((adj).counit.app X) ((adj).counit.app Y) f := by
  apply IsPullback.of_map_of_faithful (Over.forget U)
  simp only [Functor.comp_map, Over.forget_map, Over.mapPullbackAdj_counit_app, Over.homMk_left, Over.map_map_left]
  change IsPullback (((R).map f).left) (pullback.fst X.hom i) (pullback.fst Y.hom i) f.left
  apply IsPullback.of_right (h₁₂ := pullback.snd Y.hom i) (h₂₂ := Y.hom)
  · simpa only [Over.pullback_map_left, pullback.lift_snd, Over.w] using
      (IsPullback.of_hasPullback X.hom i).flip
  · simp only [Over.pullback_map_left, pullback.lift_fst]
  · exact (IsPullback.of_hasPullback Y.hom i).flip

theorem unit_cartesian {X Y : Over T} (f : X ⟶ Y) :
    IsPullback f ((adj).unit.app X) ((adj).unit.app Y) (((L) ⋙ (R)).map f) :=
  IsPullback.of_vert_isIso ⟨(adj).unit.naturality f⟩

omit [Mono i] in
/-- Pull back both legs of a partial-map span. -/
def pullbackFunctor : Par (Over U) ⥤ Par (Over T) := inducedFunctor (Over.pullback i)

def leftAdjunctionOfPullbacks : postcompose i ⊣ pullbackFunctor i where
  unit :=
    { app := fun X => ofTotal ((adj).unit.app X.obj)
      naturality := by
        intro X Y f
        induction f using Quotient.inductionOn with | _ s =>
          exact cartesian_span_naturality (adj).unit (fun f => unit_cartesian i f) s }
  counit :=
    { app := fun Y => ofTotal ((adj).counit.app Y.obj)
      naturality := by
        intro X Y f
        induction f using Quotient.inductionOn with | _ s =>
          exact cartesian_span_naturality (adj).counit (fun f => counit_cartesian i f) s }
  left_triangle_components X := by
    change (postcompose i).map (ofTotal _) ≫ ofTotal _ = _
    rw [postcompose_total, ← ofTotal_comp]
    exact congrArg (fun f => ofTotal (X := (postcompose i).obj X) (Y := (postcompose i).obj X) f)
      ((adj).left_triangle_components X.obj)
  right_triangle_components Y := by
    change ofTotal _ ≫ (PartialMaps.inducedFunctor (Over.pullback i)).map (ofTotal _) = _
    rw [inducedFunctor_ofTotal, ← ofTotal_comp]
    exact congrArg (fun f => ofTotal (X := (pullbackFunctor i).obj Y) (Y := (pullbackFunctor i).obj Y) f)
      ((adj).right_triangle_components Y.obj)

private theorem inverse_id {A : Type*} [Category* A] [HasPullbacks A] (X : Par A) :
    inverseMono (X := X) (Y := X) (𝟙 X.obj) = 𝟙 X := rfl

def rightAdjunctionOfPullbacks : pullbackFunctor i ⊣ postcompose i where
  unit :=
    { app := fun Y => inverseMono ((adj).counit.app Y.obj)
      naturality := by
        intro X Y f
        induction f using Quotient.inductionOn with | _ s =>
          exact cartesian_inverse_span_naturality (adj).counit (fun f => counit_cartesian i f) s }
  counit :=
    { app := fun X => inverseMono ((adj).unit.app X.obj)
      naturality := by
        intro X Y f
        induction f using Quotient.inductionOn with | _ s =>
          exact cartesian_inverse_span_naturality (adj).unit (fun f => unit_cartesian i f) s }
  left_triangle_components Y := by
    change (PartialMaps.inducedFunctor (Over.pullback i)).map (inverseMono _) ≫ inverseMono _ = _
    rw [inducedFunctor_inverseMono, ← inverseMono_comp]
    exact (inverseMono_congr ((adj).right_triangle_components Y.obj)).trans (inverse_id _)
  right_triangle_components X := by
    change inverseMono _ ≫ (PartialMaps.inducedFunctor (Over.map i)).map (inverseMono _) = _
    rw [inducedFunctor_inverseMono, ← inverseMono_comp]
    exact (inverseMono_congr ((adj).left_triangle_components X.obj)).trans (inverse_id _)

theorem right_unit (Y : Par (Over U)) :
    (rightAdjunctionOfPullbacks i).unit.app Y = inverseMono ((adj).counit.app Y.obj) := rfl

/-- The right unit is total precisely for families whose structural morphism factors through i. -/
theorem right_unit_total_iff (Y : Par (Over U)) :
    isTotal ((rightAdjunctionOfPullbacks i).unit.app Y) ↔ ∃ g : Y.obj.left ⟶ T, g ≫ i = Y.obj.hom := by
  let m := (adj).counit.app Y.obj
  have hm : m.left = pullback.fst Y.obj.hom i := by
    simp only [m, Over.mapPullbackAdj_counit_app, Over.homMk_left]
  constructor
  · intro ht
    have h := Raw.left_isIso_of_total (Raw.monoInverse (X := (⟨((R) ⋙ (L)).obj Y.obj⟩ : Par (Over U)))
      (Y := Y) m) ht
    change IsIso m at h
    let v := (inv m).left
    have hv : v ≫ m.left = 𝟙 Y.obj.left :=
      congrArg (fun k => k.left) (IsIso.inv_hom_id m)
    refine ⟨v ≫ pullback.snd Y.obj.hom i, ?_⟩
    rw [Category.assoc, ← pullback.condition, ← hm, ← Category.assoc, hv, Category.id_comp]
  · rintro ⟨g, hg⟩
    have hm' : IsIso m.left := by
      rw [hm]
      exact (pullbackFactorIso Y.obj.hom i g hg).isIso_hom
    have : IsIso ((Over.forget U).map m) := hm'
    have hm'' : IsIso m := isIso_of_reflects_iso m (Over.forget U)
    rw [right_unit]
    change isTotal (inverseMono m)
    have eq : inverseMono (X := (⟨((R) ⋙ (L)).obj Y.obj⟩ : Par (Over U))) (Y := Y) m =
        ofTotal (inv m) := by
      calc
        _ = (ofTotal (inv m) ≫ ofTotal m) ≫ inverseMono m := by
          rw [← ofTotal_comp, IsIso.inv_hom_id, ofTotal_id, Category.id_comp]
        _ = _ := by rw [Category.assoc, total_inverseMono, Category.comp_id]
    rw [eq]
    exact ofTotal_total _

end CategoricalEssentialIncompleteness.V46.MonicPartialSliceComparison
