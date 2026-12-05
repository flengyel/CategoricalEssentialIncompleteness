module

public import CategoricalEssentialIncompleteness.V46InternalPathInterpretation

/-! # Composing an interpreted path with an arbitrary starting arrow -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.InternalGraphPaths.Interpretation
open Action
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
omit [FinitaryExtensive D]
variable {E V O H U : D} {s t : E ⟶ V} {B : InternalCategoryOn O H} (J : Interpretation s t B)

abbrev ComposableStates := pullback B.target (J.arrow ≫ B.source)
def firstArrow : J.ComposableStates ⟶ H := pullback.fst _ _
def secondState : J.ComposableStates ⟶ J.States := pullback.snd _ _
def pairVertex : J.ComposableStates ⟶ V := J.secondState ≫ J.vertex
theorem pair_condition : J.firstArrow ≫ B.target = J.secondState ≫ J.arrow ≫ B.source := pullback.condition

def pairState (a : U ⟶ H) (i : U ⟶ J.States) (h : a ≫ B.target = i ≫ J.arrow ≫ B.source) : U ⟶ J.ComposableStates :=
  pullback.lift a i h

@[simp, reassoc] theorem pair_first (a : U ⟶ H) (i : U ⟶ J.States) (h) : J.pairState a i h ≫ J.firstArrow = a := pullback.lift_fst _ _ _
@[simp, reassoc] theorem pair_second (a : U ⟶ H) (i : U ⟶ J.States) (h) : J.pairState a i h ≫ J.secondState = i := pullback.lift_snd _ _ _

def compositeState : J.ComposableStates ⟶ J.States :=
  J.state (B.compose J.firstArrow (J.secondState ≫ J.arrow) (J.pair_condition.trans (Category.assoc ..).symm)) J.pairVertex
    (by rw [B.compose_target, Category.assoc, J.state_over, ← Category.assoc]; rfl)

theorem composite_arrow (i : U ⟶ J.ComposableStates) :
    (i ≫ J.compositeState) ≫ J.arrow = B.compose (i ≫ J.firstArrow) ((i ≫ J.secondState) ≫ J.arrow)
      (by rw [Category.assoc, J.pair_condition, Category.assoc, Category.assoc]) := by
  rw [Category.assoc, compositeState, state_arrow, B.precompose]
  congr 1
  rw [Category.assoc]

theorem composite_vertex : J.compositeState ≫ J.vertex = J.pairVertex := J.state_vertex ..

def appendPair (e : U ⟶ E) (i : U ⟶ J.ComposableStates) (h : e ≫ s = i ≫ J.pairVertex) : U ⟶ J.ComposableStates :=
  J.pairState (i ≫ J.firstArrow) (J.appendEdge e (i ≫ J.secondState) (h.trans (Category.assoc ..).symm)) (by
    rw [Category.assoc, J.pair_condition, appendEdge, state_arrow_assoc, B.compose_source, Category.assoc, Category.assoc])

theorem precompose_pair {Z : D} (z : Z ⟶ U) (e : U ⟶ E) (i : U ⟶ J.ComposableStates) (h : e ≫ s = i ≫ J.pairVertex) :
    z ≫ J.appendPair e i h = J.appendPair (z ≫ e) (z ≫ i) (by simp [h]) := by
  apply pullback.hom_ext
  · change (z ≫ J.appendPair e i h) ≫ J.firstArrow = J.appendPair .. ≫ J.firstArrow
    simp [appendPair]
  · change (z ≫ J.appendPair e i h) ≫ J.secondState = J.appendPair .. ≫ J.secondState
    simp only [Category.assoc, appendPair, pair_second, J.precompose_append]

theorem appendPair_vertex (e : U ⟶ E) (i : U ⟶ J.ComposableStates) (h : e ≫ s = i ≫ J.pairVertex) :
    J.appendPair e i h ≫ J.pairVertex = e ≫ t := (J.pair_second_assoc _ _ _ J.vertex).trans (J.state_vertex ..)

def pairAction : Action s t J.pairVertex where
  act := J.appendPair (pullback.fst _ _) (pullback.snd _ _) pullback.condition
  over := J.appendPair_vertex _ _ _

theorem pair_apply (e : U ⟶ E) (i : U ⟶ J.ComposableStates) (h : e ≫ s = i ≫ J.pairVertex) :
    J.pairAction.applyEdge e i h = J.appendPair e i h := by
  change pullback.lift e i h ≫ J.appendPair (pullback.fst _ _) (pullback.snd _ _) pullback.condition = _
  rw [J.precompose_pair]
  congr 1 <;> simp

def secondEquivariant : J.pairAction.Hom J.action where
  map := J.secondState
  over := rfl
  step e i h := by rw [J.pair_apply, J.apply_edge, appendPair, pair_second]

def composeEquivariant : J.pairAction.Hom J.action where
  map := J.compositeState
  over := J.composite_vertex
  step e i h := by
    rw [J.pair_apply, J.apply_edge]
    apply pullback.hom_ext
    · change (J.appendPair e i h ≫ J.compositeState) ≫ J.arrow = J.appendEdge .. ≫ J.arrow
      simp only [J.composite_arrow, appendPair, pair_first, pair_second, appendEdge, state_arrow]
      exact (B.associative _ _ _ _ _).symm
    · change (J.appendPair e i h ≫ J.compositeState) ≫ J.vertex = J.appendEdge .. ≫ J.vertex
      rw [Category.assoc, J.composite_vertex, J.appendPair_vertex]
      exact (J.state_vertex ..).symm

end CategoricalEssentialIncompleteness.V46.InternalGraphPaths.Interpretation
