module

public import CategoricalEssentialIncompleteness.V46InternalCategoryOperations

/-! # Interpreting the edges of a graph in an internal category -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.InternalGraphPaths
open Action
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V O H U : D} {s t : E ⟶ V} {B : InternalCategoryOn O H}

/-- A graph morphism to the underlying graph of the target internal category. -/
structure Interpretation (s t : E ⟶ V) (B : InternalCategoryOn O H) where
  vertices : V ⟶ O
  edges : E ⟶ H
  source : edges ≫ B.source = s ≫ vertices
  target : edges ≫ B.target = t ≫ vertices

namespace Interpretation
variable (J : Interpretation s t B)
abbrev States := pullback B.target J.vertices
def arrow : J.States ⟶ H := pullback.fst _ _
def vertex : J.States ⟶ V := pullback.snd _ _
omit [FinitaryExtensive D] in
theorem state_over : J.arrow ≫ B.target = J.vertex ≫ J.vertices := pullback.condition

def state (a : U ⟶ H) (v : U ⟶ V) (h : a ≫ B.target = v ≫ J.vertices) : U ⟶ J.States := pullback.lift a v h

omit [FinitaryExtensive D] in
@[simp, reassoc] theorem state_arrow (a : U ⟶ H) (v : U ⟶ V) (h) : J.state a v h ≫ J.arrow = a := pullback.lift_fst _ _ _
omit [FinitaryExtensive D] in
@[simp, reassoc] theorem state_vertex (a : U ⟶ H) (v : U ⟶ V) (h) : J.state a v h ≫ J.vertex = v := pullback.lift_snd _ _ _

def initialState (v : U ⟶ V) : U ⟶ J.States := J.state ((v ≫ J.vertices) ≫ B.identity) v (by
  rw [Category.assoc, B.identity_target, Category.comp_id])

omit [FinitaryExtensive D] in
theorem startComposable (e : U ⟶ E) (i : U ⟶ J.States) (h : e ≫ s = i ≫ J.vertex) :
    (i ≫ J.arrow) ≫ B.target = (e ≫ J.edges) ≫ B.source := by
  rw [Category.assoc, J.state_over, Category.assoc, J.source, ← Category.assoc e, h, Category.assoc]

def appendEdge (e : U ⟶ E) (i : U ⟶ J.States) (h : e ≫ s = i ≫ J.vertex) : U ⟶ J.States :=
  J.state (B.compose (i ≫ J.arrow) (e ≫ J.edges) (J.startComposable e i h)) (e ≫ t)
    (by rw [B.compose_target, Category.assoc, J.target, Category.assoc])

omit [FinitaryExtensive D] in
theorem precompose_append {Z : D} (z : Z ⟶ U) (e : U ⟶ E) (i : U ⟶ J.States) (h : e ≫ s = i ≫ J.vertex) :
    z ≫ J.appendEdge e i h = J.appendEdge (z ≫ e) (z ≫ i) (by simp [h]) := by
  apply pullback.hom_ext
  · change (z ≫ J.appendEdge e i h) ≫ J.arrow = J.appendEdge .. ≫ J.arrow
    simp only [Category.assoc, appendEdge, state_arrow, B.precompose]
  · change (z ≫ J.appendEdge e i h) ≫ J.vertex = J.appendEdge .. ≫ J.vertex
    simp [appendEdge]

def action : Action s t J.vertex where
  act := J.appendEdge (pullback.fst _ _) (pullback.snd _ _) pullback.condition
  over := J.state_vertex _ _ _

omit [FinitaryExtensive D] in
theorem apply_edge (e : U ⟶ E) (i : U ⟶ J.States) (h : e ≫ s = i ≫ J.vertex) :
    J.action.applyEdge e i h = J.appendEdge e i h := by
  change pullback.lift e i h ≫ J.appendEdge (pullback.fst _ _) (pullback.snd _ _) pullback.condition = _
  rw [J.precompose_append]
  congr 1 <;> simp

variable (L : StableListAlgebra E) (M : StableListAlgebra V)
def evaluatePath (p : U ⟶ paths L M s t) : U ⟶ H :=
  evaluate L M J.action p (J.initialState (p ≫ InternalGraphPaths.source L M s t))
    (J.state_vertex ..).symm ≫ J.arrow

theorem evaluate_target (p : U ⟶ paths L M s t) :
    J.evaluatePath L M p ≫ B.target = (p ≫ InternalGraphPaths.target L M s t) ≫ J.vertices := by
  rw [evaluatePath, Category.assoc, J.state_over, ← Category.assoc, evaluate_over]

theorem evaluate_source (p : U ⟶ paths L M s t) :
    J.evaluatePath L M p ≫ B.source = (p ≫ InternalGraphPaths.source L M s t) ≫ J.vertices := by
  rw [evaluatePath, Category.assoc]
  apply (J.action.observable L M (J.arrow ≫ B.source) ?_ _ _ _).trans
  · rw [initialState, J.state_arrow_assoc, Category.assoc, B.identity_source, Category.comp_id]
  · intro Z e i h
    rw [J.apply_edge, appendEdge, J.state_arrow_assoc, B.compose_source, Category.assoc]

theorem evaluate_identity (v : U ⟶ V) :
    J.evaluatePath L M (v ≫ identityPath L M s t) = (v ≫ J.vertices) ≫ B.identity := by
  simp [evaluatePath, initialState, Action.evaluate_identity]

theorem evaluate_precompose {Z : D} (z : Z ⟶ U) (p : U ⟶ paths L M s t) :
    z ≫ J.evaluatePath L M p = J.evaluatePath L M (z ≫ p) := by
  unfold evaluatePath
  rw [← Category.assoc, comp_evaluate]
  apply congrArg (· ≫ J.arrow)
  apply evaluate_congr L M J.action rfl
  apply pullback.hom_ext <;> simp [initialState, state]

end Interpretation
end CategoricalEssentialIncompleteness.V46.InternalGraphPaths
