module

public import CategoricalEssentialIncompleteness.V46SliceListConstructors

/-! # Evaluation in the slice algebra of paths

The action on a list of loops appends the supplied path. In particular,
its action on the empty path returns that path itself.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.SlicePathLists
open InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E P Q U : D} (L : StableListAlgebra E) (M : StableListAlgebra P) (p : E ⟶ P) (g : Q ⟶ P)

def appendPath (v : U ⟶ paths L M p p) (w : U ⟶ (words L M p g).left)
    (h : v ≫ source L M p p = w ≫ (words L M p g).hom ≫ g) : U ⟶ (words L M p g).left :=
  pullback.lift (w ≫ (words L M p g).hom)
    (compose L M p p (w ≫ pathOf L M p g) v (by simp [← endpoints_eq, pathOf_source, h]))
    (by simp [pathOf_source])

@[simp, reassoc] theorem append_parameter (v : U ⟶ paths L M p p) (w : U ⟶ (words L M p g).left) (h) :
    appendPath L M p g v w h ≫ (words L M p g).hom = w ≫ (words L M p g).hom := pullback.lift_fst _ _ _

@[simp, reassoc] theorem append_path (v : U ⟶ paths L M p p) (w : U ⟶ (words L M p g).left) (h) :
    appendPath L M p g v w h ≫ pathOf L M p g =
      compose L M p p (w ≫ pathOf L M p g) v (by simp [← endpoints_eq, pathOf_source, h]) := pullback.lift_snd _ _ _

theorem comp_appendPath {Z : D} (k : Z ⟶ U) (v : U ⟶ paths L M p p) (w : U ⟶ (words L M p g).left) (h) :
    k ≫ appendPath L M p g v w h = appendPath L M p g (k ≫ v) (k ≫ w) (by simp [h]) := by
  apply pullback.hom_ext
  · change (k ≫ _) ≫ (words L M p g).hom = _ ≫ (words L M p g).hom
    rw [Category.assoc, append_parameter, append_parameter, Category.assoc]
  · change (k ≫ _) ≫ pathOf L M p g = _ ≫ pathOf L M p g
    rw [Category.assoc, append_path, append_path, precompose_compose]
    exact compose_congr L M (Category.assoc _ _ _).symm rfl

theorem append_empty (v : U ⟶ paths L M p p) (w : U ⟶ (words L M p g).left) (h)
    (hw : v ≫ word L M p p = L.emptyWord U) : appendPath L M p g v w h = w := by
  apply pullback.hom_ext
  · exact append_parameter L M p g v w h
  · change appendPath L M p g v w h ≫ pathOf L M p g = w ≫ pathOf L M p g
    rw [append_path]
    apply hom_ext L M p p
    · simp
    · simp [← endpoints_eq, pathOf_source]
    · simp [hw]

theorem append_cons (v : U ⟶ paths L M p p) (w : U ⟶ (words L M p g).left) (h) (e : U ⟶ E) (t)
    (hw : v ≫ word L M p p = L.consEntry e t) :
    appendPath L M p g v w h = appendPath L M p g (remainder L M p p v e t hw)
      (add L M p g e w (((cons_condition L M p p v e t hw).1.trans h).trans (Category.assoc _ _ _).symm))
      (by rw [remainder_source, add_parameter_assoc, (cons_condition L M p p v e t hw).1, h]) := by
  apply pullback.hom_ext
  · change _ ≫ (words L M p g).hom = _ ≫ (words L M p g).hom
    rw [append_parameter, append_parameter, add_parameter]
  · change _ ≫ pathOf L M p g = _ ≫ pathOf L M p g
    rw [append_path, append_path]
    let a := w ≫ pathOf L M p g
    let q := e ≫ edgePath L M p p
    let r := remainder L M p p v e t hw
    have he : a ≫ target L M p p = q ≫ source L M p p := by
      simp [a, q, ← endpoints_eq, pathOf_source, (cons_condition L M p p v e t hw).1, h]
    have hr : q ≫ target L M p p = r ≫ source L M p p := by simp [q, r]
    have hs := compose_assoc L M p p a q r he hr
    apply Eq.trans _ (hs.symm.trans _)
    · exact compose_congr L M rfl (edge_remainder L M p p v e t hw).symm
    · exact compose_congr L M (add_path L M p g e w _).symm rfl

theorem path_algebra_action :
    Action.actPath L M (graphAction p g (algebra L M p g)) =
    appendPath L M p g (Action.remaining L M) (Action.value L M) (Action.remaining_source L M) := by
  symm
  apply Action.actPath_unique L M (graphAction p g (algebra L M p g))
  · intro Z a h
    rw [comp_appendPath]
    exact append_empty L M p g _ _ _ ((Category.assoc _ _ _).trans h)
  · intro Z a e t h
    rw [comp_appendPath, comp_appendPath]
    let v := a ≫ Action.remaining L M
    have hv : v ≫ word L M p p = L.consEntry e t := (Category.assoc _ _ _).trans h
    apply (append_cons L M p g v (a ≫ Action.value L M) _ e t hv).trans
    apply pullback.hom_ext
    · change _ ≫ (words L M p g).hom = _ ≫ (words L M p g).hom
      rw [append_parameter, append_parameter, add_parameter]
      simp only [Action.advanceCons, Action.make_value, graphAction_apply, consValue_paths, add_parameter]
    · change _ ≫ pathOf L M p g = _ ≫ pathOf L M p g
      rw [append_path, append_path]
      apply compose_congr L M
      · simp [Action.advanceCons, consValue_paths, graphAction_apply]
      · simp [Action.advanceCons, v]

theorem zeroValue_paths : zeroValue p g (algebra L M p g) = empty L M p g (𝟙 Q) := by
  let a : Over.mk (𝟙 Q) ⟶ ⊤_ (Over Q) := terminal.from _
  have he : a.left ≫ (⊤_ (Over Q)).hom = 𝟙 Q := Over.w a
  change a.left ≫ empty L M p g _ = empty L M p g (𝟙 Q)
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ (words L M p g).hom = _ ≫ (words L M p g).hom
    rw [Category.assoc, empty_parameter, empty_parameter, he]
  · change (_ ≫ _) ≫ pathOf L M p g = _ ≫ pathOf L M p g
    rw [Category.assoc, empty_path, empty_path]
    simp only [Category.assoc, ← Category.assoc a.left (⊤_ (Over Q)).hom, he]

theorem fold_self : fold L M p g (algebra L M p g) = 𝟙 (words L M p g) := by
  apply Over.OverMorphism.ext
  change Action.evaluate _ _ _ _ _ _ = 𝟙 _
  rw [Action.evaluate, path_algebra_action, comp_appendPath]
  apply pullback.hom_ext
  · change _ ≫ (words L M p g).hom = 𝟙 _ ≫ (words L M p g).hom
    simp only [append_parameter, Action.make_value, Category.assoc, zeroValue_paths, empty_parameter, Category.comp_id, Category.id_comp]
  · change _ ≫ pathOf L M p g = 𝟙 _ ≫ pathOf L M p g
    rw [append_path]
    apply hom_ext L M p p
    · simp [zeroValue_paths, pathOf_source]
    · simp
    · simp [zeroValue_paths]

end CategoricalEssentialIncompleteness.V46.SlicePathLists
