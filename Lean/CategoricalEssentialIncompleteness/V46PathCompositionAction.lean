module

public import CategoricalEssentialIncompleteness.V46ComposedPathActions

/-! # The graph action on paths by appending edges

Its action along a composable path is concatenation with that path. This
also applies to any starting path with a prescribed source.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.InternalGraphPaths
open Action
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V U : D} (L : StableListAlgebra E) (M : StableListAlgebra V) (s t : E ⟶ V)

def compositionAction : Action s t (target L M s t) where
  act := compose L M s t (pullback.snd s (target L M s t)) (pullback.fst _ _ ≫ edgePath L M s t)
    (by rw [Category.assoc, edge_source]; exact pullback.condition.symm)
  over := by simp

theorem compositionAction_apply (e : U ⟶ E) (p : U ⟶ paths L M s t) (h : e ≫ s = p ≫ target L M s t) :
    (compositionAction L M s t).applyEdge e p h =
      compose L M s t p (e ≫ edgePath L M s t) (by simpa using h.symm) := by
  unfold Action.applyEdge compositionAction
  rw [precompose_compose]
  apply compose_congr <;> simp

def compositeRun (a : U ⟶ Run L M (s := s) (t := t) (target L M s t)) :=
  compose L M s t (a ≫ value L M) (a ≫ remaining L M) (by simp [remaining_source])

theorem comp_compositeRun {Z : D} (k : Z ⟶ U) (a : U ⟶ Run L M (s := s) (t := t) (target L M s t)) :
    k ≫ compositeRun L M s t a = compositeRun L M s t (k ≫ a) := by
  rw [compositeRun, precompose_compose]
  apply compose_congr <;> simp

theorem compositionAction_path : actPath L M (compositionAction L M s t) = compositeRun L M s t (𝟙 _) := by
  symm
  apply actPath_unique L M (compositionAction L M s t)
  · intro Z a h
    rw [comp_compositeRun, Category.comp_id, compositeRun]
    apply hom_ext L M s t
    · simp
    · simp only [compose_target]
      have he := empty_endpoints L M s t (a ≫ remaining L M) ((Category.assoc _ _ _).trans h)
      simpa only [Category.assoc, remaining_source] using he.symm
    · have he : (a ≫ remaining L M) ≫ word L M s t = L.emptyWord Z := (Category.assoc _ _ _).trans h
      rw [compose_word, he, L.concat_empty]
  · intro Z a e w h
    rw [comp_compositeRun, comp_compositeRun, Category.comp_id]
    let p := a ≫ value L M
    let q := a ≫ remaining L M
    have hw : q ≫ word L M s t = L.consEntry e w := (Category.assoc _ _ _).trans h
    let r := remainder L M s t q e w hw
    have h₁ : p ≫ target L M s t = (e ≫ edgePath L M s t) ≫ source L M s t := by
      simpa only [p, q, Category.assoc, remaining_source, edge_source] using (cons_condition L M s t q e w hw).1.symm
    have h₂ : (e ≫ edgePath L M s t) ≫ target L M s t = r ≫ source L M s t := by simp [r]
    have ha := compose_assoc L M s t p (e ≫ edgePath L M s t) r h₁ h₂
    apply Eq.trans _ (ha.symm.trans _)
    · exact compose_congr L M rfl (edge_remainder L M s t q e w hw).symm
    · unfold compositeRun
      apply compose_congr L M
      · simp only [advanceCons, Category.comp_id, make_value, compositionAction_apply]
        rfl
      · simp [advanceCons, r, q]

/-- Acting on a starting path appends the entire traversed path. -/
theorem evaluate_compositionAction (p q : U ⟶ paths L M s t) (h : q ≫ source L M s t = p ≫ target L M s t) :
    evaluate L M (compositionAction L M s t) q p h = compose L M s t p q h.symm := by
  rw [evaluate, compositionAction_path, comp_compositeRun, Category.comp_id, compositeRun]
  apply compose_congr <;> simp

end CategoricalEssentialIncompleteness.V46.InternalGraphPaths
