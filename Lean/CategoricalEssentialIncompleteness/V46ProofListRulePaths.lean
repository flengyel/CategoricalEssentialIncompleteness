module

public import CategoricalEssentialIncompleteness.V46ProofListSuffixes
public import CategoricalEssentialIncompleteness.V46PathCompositionAction

/-! # Composing the conclusion of a rule with preceding proof paths

The prefixed conclusion path is the prefixed path of its premise tuple followed
by the same rule edge at the enlarged prefix. This is the single-edge equation
for the evaluation of lists of proofs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.RuleStackPaths
open InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X) {F : D} {N : ℕ} (R : RulePresentation F N) {U : D}
local notation "T" => derivations lists R
local notation "L" => lists (Over.left (derivations lists R))

@[simp, reassoc] theorem operation_algebra (i : Fin (N+1)) : operation R (algebra lists R) i = rulePath lists R i :=
  Sigma.ι_comp_desc _ _

abbrev composedProofPath := composeProofs lists R ≫ underlyingPath lists R

@[reassoc] theorem composedProofPath_target : composedProofPath lists R ≫ pathTarget lists R =
    labels lists R (algebra lists R) := (Category.assoc _ _ _).trans (composeProofs_target lists R)

theorem rulePath_decomposes (i : Fin (N+1)) (x : U ⟶ R.ruleObject (T) i) :
    ∃ h, (x ≫ rulePath lists R i) ≫ proofPath lists R =
      compose _ _ _ _ (premisePaths lists R i (x ≫ premiseTuple lists R i) ≫ underlyingPath lists R)
      (ruleEdge lists R i (x ≫ pullback.fst _ _) ((lists F).emptyWord U) ≫ edgePath _ _ _ _) h := by
  let p := (argumentsPath lists R i (premiseTuple lists R i)).1
  let e := lastEdge lists R i ≫ edgePath (lists (∐ (edge lists R))) (lists (stack (F := F) lists)) (source lists R) (target lists R)
  have hp : x ≫ p = premisePaths lists R i (x ≫ premiseTuple lists R i) ≫ underlyingPath lists R := by
    apply Eq.trans _ (congrArg (· ≫ underlyingPath lists R) (comp_premisePaths lists R x i _))
    exact (congrArg (x ≫ ·) (premisePaths_path lists R i _).symm).trans (Category.assoc _ _ _).symm
  have he : x ≫ e = ruleEdge lists R i (x ≫ pullback.fst _ _) ((lists F).emptyWord U) ≫ edgePath _ _ _ _ := by
    simp [e, lastEdge, ruleEdge, prod.comp_lift_assoc]
    exact congrArg (fun z => prod.lift (x ≫ pullback.fst _ _) z ≫ Sigma.ι (edge lists R) i ≫ edgePath _ _ _ _)
      ((lists F).comp_emptyWord x)
  have hc : p ≫ pathTarget lists R = e ≫ pathSource lists R := by
    apply (arguments_last lists R i).trans
    simp only [e, pathSource, Category.assoc, edge_source]
  have hx : (x ≫ p) ≫ pathTarget lists R = (x ≫ e) ≫ pathSource lists R := by simp only [Category.assoc, hc]
  refine ⟨(congrArg (· ≫ pathTarget lists R) hp.symm).trans (hx.trans (congrArg (· ≫ pathSource lists R) he)), ?_⟩
  rw [Category.assoc, rulePath_path, precompose_compose]
  exact compose_congr _ _ hp he

theorem composeProofs_rule (i : Fin (N+1)) (x : U ⟶ R.ruleObject (T) i) (v : U ⟶ (L).algebra.carrier) :
    ∃ h, (L).concat v ((x ≫ operation R (algebra lists R) i) ≫ (L).singleton) ≫ composedProofPath lists R =
      compose _ _ _ _ ((L).withSuffix i v (x ≫ premiseTuple lists R i) ≫ composedProofPath lists R)
        (ruleEdge lists R i (x ≫ pullback.fst _ _) (v ≫ labels lists R (algebra lists R)) ≫ edgePath _ _ _ _) h := by
  let a := v ≫ composeProofs lists R
  let b := premisePaths lists R i (x ≫ premiseTuple lists R i)
  let u := x ≫ operation R (algebra lists R) i
  let s := a ≫ endpoint lists R
  let p := a ≫ underlyingPath lists R
  let q := b ≫ underlyingPath lists R
  let e := ruleEdge lists R i (x ≫ pullback.fst _ _) ((lists F).emptyWord U) ≫ edgePath (lists (∐ (edge lists R))) (lists (stack (F := F) lists)) (source lists R) (target lists R)
  let e' := ruleEdge lists R i (x ≫ pullback.fst _ _) (v ≫ labels lists R (algebra lists R)) ≫ edgePath (lists (∐ (edge lists R))) (lists (stack (F := F) lists)) (source lists R) (target lists R)
  have hs : s = v ≫ labels lists R (algebra lists R) := by rw [show s = (v ≫ composeProofs lists R) ≫ endpoint lists R from rfl, Category.assoc, composeProofs_target]; rfl
  obtain ⟨hq, hr⟩ := rulePath_decomposes lists R i x
  have hpath : u ≫ proofPath lists R = compose _ _ _ _ q e hq := by
    simpa only [u, operation_algebra] using hr
  have hg : prefixPath lists R s e = e' := by
    unfold e e'
    rw [prefixPath_ruleEdge, StableListAlgebra.concat_empty, hs]
  have hc : p ≫ pathTarget lists R = prefixPath lists R s q ≫ pathSource lists R := by
    simp [p, q, s, endpoint, fromEmpty_source]
  have hd : prefixPath lists R s q ≫ pathTarget lists R = e' ≫ pathSource lists R := by
    rw [← hg, prefixPath_source, prefixPath_target, hq]
  have hpre : (L).withSuffix i v (x ≫ premiseTuple lists R i) ≫ composedProofPath lists R =
      compose _ _ _ _ p (prefixPath lists R s q) hc := by
    rw [composedProofPath, ← Category.assoc, composeProofs_suffix, joinPaths_path]
  have hv : ((L).withSuffix i v (x ≫ premiseTuple lists R i) ≫ composedProofPath lists R) ≫ pathTarget lists R =
      e' ≫ pathSource lists R := by rw [hpre, compose_target]; exact hd
  refine ⟨hv, ?_⟩
  apply (Category.assoc ((L).concat v (u ≫ (L).singleton)) (composeProofs lists R) (underlyingPath lists R)).symm.trans
  apply (congrArg (· ≫ underlyingPath lists R) (composeProofs_snoc lists R v u)).trans
  apply (joinPaths_path lists R a (proofFromEmpty lists R u)).trans
  apply Eq.trans _ ((compose_assoc _ _ _ _ p (prefixPath lists R s q) e' hc hd).symm.trans _)
  · apply compose_congr _ _ rfl
    apply Eq.trans _ ((prefixPath_compose lists R s q e hq).trans _)
    · exact congrArg (prefixPath lists R s) ((proofFromEmpty_path lists R u).trans hpath)
    · exact compose_congr _ _ rfl hg
  · exact compose_congr _ _ hpre.symm rfl

end CategoricalEssentialIncompleteness.V46.RuleStackPaths
