module

public import CategoricalEssentialIncompleteness.V46PathInterpretationComposition
public import CategoricalEssentialIncompleteness.V46ComposedPathActions

/-! # Interpreted paths preserve the generating edges and composition -/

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
namespace Interpretation
variable (J : Interpretation s t B)

def seededPair (i : U ⟶ J.States) : U ⟶ J.ComposableStates :=
  J.pairState (i ≫ J.arrow) (J.initialState (i ≫ J.vertex)) (by
    simp only [initialState, state_arrow_assoc, Category.assoc, B.identity_source, Category.comp_id, J.state_over])

omit [FinitaryExtensive D] in
theorem seededComposite (i : U ⟶ J.States) : J.seededPair i ≫ J.compositeState = i := by
  apply pullback.hom_ext
  · change (J.seededPair i ≫ J.compositeState) ≫ J.arrow = i ≫ J.arrow
    simp only [J.composite_arrow, seededPair, pair_first, pair_second, initialState, state_arrow]
    have h : (i ≫ J.arrow) ≫ B.target = (i ≫ J.vertex) ≫ J.vertices := by rw [Category.assoc, J.state_over, Category.assoc]
    simpa only [h] using B.compose_identity (i ≫ J.arrow)
  · change (J.seededPair i ≫ J.compositeState) ≫ J.vertex = i ≫ J.vertex
    simp only [Category.assoc, J.composite_vertex, pairVertex, seededPair, pair_second_assoc, initialState, state_vertex]

variable (L : StableListAlgebra E) (M : StableListAlgebra V)
local notation "S" => InternalGraphPaths.source L M s t
local notation "T" => InternalGraphPaths.target L M s t

theorem evaluate_from (p : U ⟶ paths L M s t) (i : U ⟶ J.States) (h : p ≫ (S) = i ≫ J.vertex) :
    evaluate L M J.action p i h ≫ J.arrow =
      B.compose (i ≫ J.arrow) (J.evaluatePath L M p) (by rw [J.evaluate_source, h, Category.assoc, J.state_over, Category.assoc]) := by
  let j := J.seededPair i
  have hj : p ≫ (S) = j ≫ J.pairVertex := by simp only [j, seededPair, pairVertex, pair_second_assoc, initialState, state_vertex, h]
  let b := evaluate L M J.pairAction p j hj
  have hc : b ≫ J.compositeState = evaluate L M J.action p i h :=
    (Action.Hom.evaluate L M J.pairAction J.action J.composeEquivariant p j hj).trans (evaluate_congr L M J.action rfl (J.seededComposite i))
  have hs : b ≫ J.secondState = evaluate L M J.action p (J.initialState (p ≫ (S))) (J.state_vertex ..).symm := by
    apply (Action.Hom.evaluate L M J.pairAction J.action J.secondEquivariant p j hj).trans
    apply evaluate_congr L M J.action rfl
    change j ≫ J.secondState = J.initialState (p ≫ (S))
    simp only [j, seededPair, J.pair_second, h]
  have hf : b ≫ J.firstArrow = i ≫ J.arrow := by
    apply (J.pairAction.observable L M J.firstArrow ?_ p j hj).trans
    · exact J.pair_first ..
    · intro Z e a he
      rw [J.pair_apply, appendPair, J.pair_first]
  exact ((congrArg (· ≫ J.arrow) hc).symm.trans (J.composite_arrow b)).trans
    (by simp only [hf, hs]; rfl)

theorem evaluate_compose (p q : U ⟶ paths L M s t) (h : p ≫ (T) = q ≫ (S)) :
    J.evaluatePath L M (compose L M s t p q h) =
      B.compose (J.evaluatePath L M p) (J.evaluatePath L M q)
        (by rw [J.evaluate_target, J.evaluate_source, h]) := by
  unfold evaluatePath
  simp only [compose_source]
  let i := J.initialState (p ≫ (S))
  have hi : p ≫ (S) = i ≫ J.vertex := (J.state_vertex ..).symm
  exact (congrArg (· ≫ J.arrow) (Action.evaluate_compose L M J.action p q i hi h)).trans
    (J.evaluate_from L M q _ _)

theorem evaluate_edge (e : U ⟶ E) :
    J.evaluatePath L M (e ≫ edgePath L M s t) = e ≫ J.edges := by
  let p := e ≫ edgePath L M s t
  let i := J.initialState (p ≫ (S))
  have hw : p ≫ word L M s t = L.consEntry e (L.emptyWord U) := by simp [p, StableListAlgebra.consEntry,
    StableListAlgebra.emptyWord, StableListAlgebra.singleton, prod.comp_lift_assoc]
  have hi : p ≫ (S) = i ≫ J.vertex := (J.state_vertex ..).symm
  change evaluate L M J.action p i hi ≫ J.arrow = _
  rw [Action.evaluate_cons L M J.action p i hi e _ hw, Action.evaluate_empty _ _ _ _ _ _ (remainder_word L M s t p _ _ hw)]
  rw [J.apply_edge, appendEdge, state_arrow]
  have hf : i ≫ J.arrow = ((e ≫ J.edges) ≫ B.source) ≫ B.identity := by
    simp [p, i, initialState, J.source]
  simpa only [hf] using B.identity_compose (e ≫ J.edges)

end Interpretation
end CategoricalEssentialIncompleteness.V46.InternalGraphPaths
