module

public import CategoricalEssentialIncompleteness.V46RuleStackActionMorphisms
public import CategoricalEssentialIncompleteness.V46PathActionParameterEvaluation

/-! # Prefixing a stack commutes with the action of every inference path -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]

theorem StableListAlgebra.mapAt_reindex {E A P Q U : D} (L : StableListAlgebra E) (M : StableListAlgebra A)
    (g : P ⟶ Q) (f : Q ⨯ E ⟶ A) (p : U ⟶ P) (w : U ⟶ L.algebra.carrier) :
    L.mapAt M (prod.map g (𝟙 E) ≫ f) p w = L.mapAt M f (p ≫ g) w := by
  have h : L.mapAt M (prod.map g (𝟙 E) ≫ f) (prod.fst : P ⨯ L.algebra.carrier ⟶ _) prod.snd =
      L.mapAt M f (prod.fst ≫ g) prod.snd := by
    apply L.hom_ext_of_nil_cons
    · intro Z x
      simp only [StableListAlgebra.comp_mapAt, prod.lift_fst, prod.lift_fst_assoc, prod.lift_snd]
      change L.mapAt M _ x (L.emptyWord Z) = L.mapAt M f (x ≫ g) (L.emptyWord Z)
      simp
    · intro Z x a t ht
      simp only [StableListAlgebra.comp_mapAt, prod.lift_fst, prod.lift_fst_assoc, prod.lift_snd] at ht ⊢
      change L.mapAt M _ x (L.consEntry a t) = L.mapAt M f (x ≫ g) (L.consEntry a t)
      rw [StableListAlgebra.mapAt_cons, StableListAlgebra.mapAt_cons, ht, prod.lift_map_assoc, Category.comp_id]
  simpa using congrArg (prod.lift p w ≫ ·) h

namespace RuleStackPaths
open InternalGraphPaths
variable (lists : (X : D) → StableListAlgebra X) {F : D} {N : ℕ} (R : RulePresentation F N)
variable (B : Endofunctor.Algebra R.inference) {U : D}

theorem prefix_ruleEdge (i : Fin (N+1)) (r : U ⟶ R.instances i) (s v : U ⟶ stack (F := F) lists) :
    prod.lift v (ruleEdge lists R i r s) ≫ prefixEdge lists R = ruleEdge lists R i r ((lists F).concat v s) := by
  have h : prod.lift v (ruleEdge lists R i r s) = prod.lift v (prod.lift r s) ≫ prod.map (𝟙 _) (Sigma.ι (edge lists R) i) := by
    apply prod.hom_ext <;> simp [ruleEdge]
  have step : prod.lift v (prod.lift r s) ≫ prefixStep lists R i = prod.lift r ((lists F).concat v s) := by
    change prod.lift v (prod.lift r s) ≫
      prod.lift (prod.snd ≫ prod.fst) ((lists F).concat prod.fst (prod.snd ≫ prod.snd)) = _
    simp [prod.comp_lift]
  rw [h, Category.assoc, prefixEdge_injection, ← Category.assoc, step]
  rfl

def prefixGraph : GraphMap (lists B.a.left).algebra.carrier (source lists R) (target lists R) (source lists R) (target lists R) where
  edge := prod.map (labels lists R B) (𝟙 _) ≫ prefixEdge lists R
  vertex := prod.map (labels lists R B) (𝟙 _) ≫ prefixStack lists
  source := by simp [prefixEdge_source, prod.map_map_assoc]
  target := by simp [prefixEdge_target, prod.map_map_assoc]

@[simp] theorem prefixGraph_vertex (x : U ⟶ (lists B.a.left).algebra.carrier) (s : U ⟶ stack (F := F) lists) :
    (prefixGraph lists R B).vertexAt x s = (lists F).concat (x ≫ labels lists R B) s := by
  simp [prefixGraph, GraphMap.vertexAt, prefixStack]

@[simp] theorem prefixGraph_edge (i : Fin (N+1)) (x : U ⟶ (lists B.a.left).algebra.carrier) (r : U ⟶ R.instances i)
    (s : U ⟶ stack (F := F) lists) :
    (prefixGraph lists R B).edgeAt x (ruleEdge lists R i r s) =
      ruleEdge lists R i r ((lists F).concat (x ≫ labels lists R B) s) := by
  simp [prefixGraph, GraphMap.edgeAt, prod.lift_map_assoc, prefix_ruleEdge]

theorem prefixGraph_image (x : U ⟶ (lists B.a.left).algebra.carrier) (p : U ⟶ path lists R) :
    (prefixGraph lists R B).image _ _ _ _ x p = prefixPath lists R (x ≫ labels lists R B) p := by
  apply InternalGraphPaths.hom_ext _ _ (source lists R) (target lists R)
  · exact ((prefixGraph lists R B).image_source _ _ _ _ x p).trans ((prefixGraph_vertex lists R B _ _).trans
      (prefixPath_source lists R _ _).symm)
  · exact ((prefixGraph lists R B).image_target _ _ _ _ x p).trans ((prefixGraph_vertex lists R B _ _).trans
      (prefixPath_target lists R _ _).symm)
  · rw [GraphMap.image_word]
    change (lists (∐ (edge lists R))).mapAt _ (prod.map (labels lists R B) (𝟙 _) ≫ prefixEdge lists R) _ _ = _
    apply (StableListAlgebra.mapAt_reindex _ _ _ _ _ _).trans
    symm
    simp [prefixPath, InternalGraphPaths.mapAt]

def prefixActionMap : ActionMap (prefixGraph lists R B) (labels lists R B) (labels lists R B) where
  state := (lists B.a.left).concat prod.fst prod.snd
  over := by
    rw [labels, StableListAlgebra.concat_mapEntries]
    simp [prefixGraph, prefixStack]

@[simp] theorem prefixActionMap_state (x w : U ⟶ (lists B.a.left).algebra.carrier) :
    (prefixActionMap lists R B).stateAt x w = (lists B.a.left).concat x w := by
  simp [ActionMap.stateAt, prefixActionMap]

theorem concat_suffix {A : D} (n : ℕ) (u v : U ⟶ (lists A).algebra.carrier) (x : U ⟶ finitePower A n) :
    (lists A).concat u ((lists A).withSuffix n v x) = (lists A).withSuffix n ((lists A).concat u v) x := by
  rw [← concat_premises lists n, ← concat_premises lists n, StableListAlgebra.concat_assoc]

theorem prefixActionMap_steps :
    (prefixActionMap lists R B).PreservesSteps (action lists R B) (action lists R B) := by
  apply preservesSteps_of_rules
  intro i Z p x v
  let L := lists B.a.left
  let M := lists F
  let pv := L.concat p v
  rw [prefixActionMap_state]
  apply (L.concat_assoc p v _).symm.trans
  apply (ruleInput_action lists R B i x pv).symm.trans
  unfold edgeImage
  apply (action lists R B).applyEdge_congr
  · simp only [labeledInput_edge, prefixGraph_edge]
    change ruleEdge lists R i _ (pv ≫ L.mapEntries M B.a.hom) = _
    rw [StableListAlgebra.concat_mapEntries]
  · simp only [labeledInput_word, prefixActionMap_state]
    exact (concat_suffix lists _ _ _ _).symm

/-- Simultaneous prefixing of a path and its input prefixes its output by the same word of values. -/
theorem evaluate_prefix (v w : U ⟶ (lists B.a.left).algebra.carrier) (p : U ⟶ path lists R)
    (hp : p ≫ pathSource lists R = w ≫ labels lists R B) :
    InternalGraphPaths.Action.evaluate _ _ (action lists R B) (prefixPath lists R (v ≫ labels lists R B) p)
      ((lists B.a.left).concat v w) (by rw [prefixPath_source, labels, StableListAlgebra.concat_mapEntries, hp]) =
    (lists B.a.left).concat v (InternalGraphPaths.Action.evaluate _ _ (action lists R B) p w hp) := by
  have h := ActionMap.evaluate_natural (lists (∐ (edge lists R))) (lists (stack (F := F) lists))
    (lists (∐ (edge lists R))) (lists (stack (F := F) lists)) (prefixActionMap lists R B) _ _
    (prefixActionMap_steps lists R B) v p w hp
  apply Eq.trans _ (h.symm.trans (prefixActionMap_state lists R B v _))
  exact Action.evaluate_congr _ _ _ (prefixGraph_image lists R B v p).symm (prefixActionMap_state lists R B v w).symm

end RuleStackPaths
end CategoricalEssentialIncompleteness.V46
