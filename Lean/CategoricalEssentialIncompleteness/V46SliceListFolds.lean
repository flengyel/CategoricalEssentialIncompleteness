module

public import CategoricalEssentialIncompleteness.V46SliceListActions

/-! # The two constructor equations of a slice list fold -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
namespace InternalGraphPaths.Action
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V I U : D} (L : StableListAlgebra E) (M : StableListAlgebra V) {s t : E ⟶ V} {ρ : I ⟶ V}
variable (A : Action s t ρ)

theorem evaluate_edge (e : U ⟶ E) (i : U ⟶ I) (h : e ≫ s = i ≫ ρ) :
    evaluate L M A (e ≫ edgePath L M s t) i (by simpa using h) = A.applyEdge e i h := by
  let p := e ≫ edgePath L M s t
  let q := (p ≫ target L M s t) ≫ identityPath L M s t
  have hq : e ≫ t = q ≫ source L M s t := by simp [q, p]
  apply Eq.trans _ ((evaluate_edge_first L M A q e i h hq).trans _)
  · exact evaluate_congr L M A (compose_identity L M s t p).symm rfl
  · exact evaluate_identity L M A _ _ _

end InternalGraphPaths.Action
namespace SlicePathLists
open InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E P Q U : D} (L : StableListAlgebra E) (M : StableListAlgebra P) (p : E ⟶ P) (g : Q ⟶ P)
variable (B : ListAlgebra (alphabet p g))

omit [FinitaryExtensive D] in
theorem consValue_congr {e e' : U ⟶ E} {a a' : U ⟶ B.carrier.left} (he : e = e') (ha : a = a') {h h'} :
    consValue p g B e a h = consValue p g B e' a' h' := by subst e'; subst a'; rfl

omit [FinitaryExtensive D] in
theorem consValue_lift {Z : Over Q} (e : Z ⟶ alphabet p g) (a : Z ⟶ B.carrier) :
    consValue p g B (e.left ≫ pullback.snd g p) a.left (by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ g) ((Over.w e).trans (Over.w a).symm)) = (prod.lift e a ≫ B.cons).left := by
  let j : Z ⟶ Over.mk (a.left ≫ B.carrier.hom) := Over.homMk (𝟙 Z.left) (by simp)
  have hi : j ≫ consInput p g B (e.left ≫ pullback.snd g p) a.left (by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ g) ((Over.w e).trans (Over.w a).symm)) = prod.lift e a := by
    apply prod.hom_ext
    · apply Over.OverMorphism.ext
      simp only [consInput, Category.assoc, prod.lift_fst, Over.comp_left, Over.homMk_left, j, Category.id_comp]
      apply pullback.hom_ext
      · exact (pullback.lift_fst _ _ _).trans ((Over.w a).trans (Over.w e).symm)
      · exact pullback.lift_snd _ _ _
    · apply Over.OverMorphism.ext
      simp [consInput, j]
  have h := congrArg (fun m => (m ≫ B.cons).left) hi
  simpa [j, consValue, Over.comp_left] using h

theorem fold_value (w : U ⟶ (words L M p g).left) :
    w ≫ (fold L M p g B).left = Action.evaluate L M (graphAction p g B) (w ≫ pathOf L M p g)
      ((w ≫ (words L M p g).hom) ≫ zeroValue p g B) (by simp [pathOf_source, zeroValue_over_assoc]) := by
  change w ≫ Action.evaluate _ _ _ _ _ _ = _
  rw [Action.comp_evaluate]
  exact Action.evaluate_congr L M _ rfl (Category.assoc _ _ _).symm

theorem fold_empty (q : U ⟶ Q) :
    empty L M p g q ≫ (fold L M p g B).left = q ≫ zeroValue p g B := by
  rw [fold_value]
  apply Eq.trans (Action.evaluate_empty L M _ _ _ _ (by
    rw [empty_path, Category.assoc, identity_word]; simp)) _
  rw [empty_parameter]

theorem fold_add (e : U ⟶ E) (w : U ⟶ (words L M p g).left)
    (h : e ≫ p = (w ≫ (words L M p g).hom) ≫ g) :
    add L M p g e w h ≫ (fold L M p g B).left =
      consValue p g B e (w ≫ (fold L M p g B).left) (by
        rw [Category.assoc, Over.w_assoc (fold L M p g B)]
        simpa [Category.assoc] using h) := by
  let v := w ≫ pathOf L M p g
  let x := (w ≫ (words L M p g).hom) ≫ zeroValue p g B
  let A := graphAction p g B
  have hx : v ≫ source L M p p = x ≫ B.carrier.hom ≫ g := by
    simp [x, v, pathOf_source, zeroValue_over_assoc]
  have he : v ≫ target L M p p = (e ≫ edgePath L M p p) ≫ source L M p p := by
    simpa [v, ← endpoints_eq L M p, pathOf_source, Category.assoc] using h.symm
  rw [fold_value]
  apply Eq.trans _ ((Action.evaluate_compose L M A v (e ≫ edgePath L M p p) x hx he).trans _)
  · exact Action.evaluate_congr L M A (add_path L M p g e w h) (by rw [add_parameter])
  · have hi : e ≫ p = Action.evaluate L M A v x hx ≫ B.carrier.hom ≫ g := by
      rw [← Category.assoc, graphAction_preserves]
      simpa [x] using h
    apply (Action.evaluate_edge L M A e _ hi).trans
    apply (graphAction_apply p g B e (Action.evaluate L M A v x hx) hi).trans
    apply consValue_congr p g B rfl
    exact (fold_value L M p g B w).symm

end SlicePathLists
end CategoricalEssentialIncompleteness.V46
