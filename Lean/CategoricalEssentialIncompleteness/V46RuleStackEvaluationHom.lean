module

public import CategoricalEssentialIncompleteness.V46RulePremiseEvaluation

/-! # The evaluation of a proof path is a morphism of inference algebras -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.RuleStackPaths
open InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X) {F : D} {N : ℕ} (R : RulePresentation F N)
variable (B : Endofunctor.Algebra R.inference) (i : Fin (N+1))

abbrev premiseTuple := pullback.snd (R.premises i) (finitePowerMap (derivations lists R).hom i)
abbrev lastEdge := ruleEdge lists R i (pullback.fst (R.premises i) (finitePowerMap (derivations lists R).hom i)) ((lists F).emptyWord _)

theorem arguments_last :
    (argumentsPath lists R i (premiseTuple lists R i)).1 ≫ pathTarget lists R = lastEdge lists R i ≫ source lists R := by
  rw [(argumentsPath lists R i (premiseTuple lists R i)).2.2, lastEdge, ruleEdge_source, ← concat_premises,
    StableListAlgebra.empty_concat, Category.assoc]
  simpa only [premiseTuple, Category.assoc] using congrArg (· ≫ premisesWord lists F i)
    (pullback.condition (f := R.premises i) (g := finitePowerMap (derivations lists R).hom i)).symm

theorem rulePath_path :
    rulePath lists R i ≫ proofPath lists R = compose _ _ _ _
      (argumentsPath lists R i (premiseTuple lists R i)).1 (lastEdge lists R i ≫ edgePath _ _ _ _)
      (by simpa [pathSource] using arguments_last lists R i) := pullback.lift_fst _ _ _

theorem evalProof_rulePath :
    rulePath lists R i ≫ evalProof lists R B = R.ruleMap (evaluation lists R B) i ≫ operation R B i := by
  let X := pullback (R.premises i) (finitePowerMap (derivations lists R).hom i)
  let a := argumentsPath lists R i (premiseTuple lists R i)
  let v := premiseValues lists R B i (premiseTuple lists R i)
  let e := lastEdge lists R i
  let L := lists B.a.left
  let q := R.ruleMap (evaluation lists R B) i
  have ha : a.1 ≫ pathSource lists R = L.emptyWord X ≫ labels lists R B := by
    rw [a.2.1, labels, StableListAlgebra.empty_mapEntries]
  have hv : v ≫ labels lists R B = a.1 ≫ pathTarget lists R := by
    have ih := evaluate_arguments lists R B i (premiseTuple lists R i)
    change actOn lists R B a.1 (L.emptyWord X) ha = v at ih
    rw [← ih]
    exact Action.evaluate_over _ _ _ _ _ _
  have he : e ≫ source lists R = v ≫ labels lists R B := (arguments_last lists R i).symm.trans hv.symm
  have hc : a.1 ≫ pathTarget lists R = (e ≫ edgePath _ _ _ _) ≫ pathSource lists R := by
    apply (arguments_last lists R i).trans
    simp only [pathSource, Category.assoc, edge_source]
    rfl
  have hfinal : (action lists R B).applyEdge e v he = (q ≫ operation R B i) ≫ L.singleton := by
    have h := ruleInput_action lists R B i q (L.emptyWord X)
    apply Eq.trans _ (h.trans (L.empty_concat _))
    apply (action lists R B).applyEdge_congr
    · simp only [e, lastEdge, q, RulePresentation.ruleMap_fst]
      apply congrArg (ruleEdge lists R i _)
      exact (L.empty_mapEntries (lists F) B.a.hom).symm
    · apply Eq.trans _ (concat_premises lists (F := B.a.left) i (L.emptyWord X) (q ≫ pullback.snd _ _))
      apply Eq.trans _ (L.empty_concat _).symm
      have hq : q ≫ pullback.snd _ _ = premiseTuple lists R i ≫ finitePowerMap (evalProof lists R B) i :=
        R.ruleMap_snd (evaluation lists R B) i
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ premisesWord lists B.a.left i) hq.symm)
  apply L.singleton_injective
  apply (evaluate_proof lists R B (rulePath lists R i)).symm.trans
  apply Eq.trans _ hfinal
  apply Eq.trans _ (Action.evaluate_edge (lists (∐ (edge lists R))) (lists (stack (F := F) lists)) (action lists R B) e v he)
  apply Eq.trans _ ((Action.evaluate_compose _ _ (action lists R B) a.1 (e ≫ edgePath _ _ _ _)
    (L.emptyWord X) ha hc).trans _)
  · exact Action.evaluate_congr _ _ _ (rulePath_path lists R i) rfl
  · exact Action.evaluate_congr _ _ _ rfl (evaluate_arguments lists R B i _)

/-- The action on the empty input respects every operation of the inference endofunctor. -/
def evaluationHom : algebra lists R ⟶ B where
  f := evaluation lists R B
  h := by
    apply Over.OverMorphism.ext
    apply Sigma.hom_ext
    intro i
    change Sigma.ι _ i ≫ (Sigma.desc (fun j => R.ruleMap (evaluation lists R B) j ≫ Sigma.ι _ j) ≫ B.str.left) =
      Sigma.ι _ i ≫ (Sigma.desc (rulePath lists R) ≫ evalProof lists R B)
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
    exact ((Category.assoc _ _ _).trans (evalProof_rulePath lists R B i).symm)

end CategoricalEssentialIncompleteness.V46.RuleStackPaths
