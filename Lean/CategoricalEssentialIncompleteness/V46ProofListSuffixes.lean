module

public import CategoricalEssentialIncompleteness.V46ComposingProofLists
public import CategoricalEssentialIncompleteness.V46RuleStackEvaluationHom

/-! # Proof-list composition on an ordered finite suffix -/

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

def premisePaths (n : ℕ) (x : U ⟶ finitePower (T).left n) : U ⟶ fromEmpty lists R :=
  fromPath lists R (argumentsPath lists R n x).1 (argumentsPath lists R n x).2.1

@[simp, reassoc] theorem premisePaths_path (n : ℕ) (x : U ⟶ finitePower (T).left n) :
    premisePaths lists R n x ≫ underlyingPath lists R = (argumentsPath lists R n x).1 := fromPath_path _ _ _ _

@[simp] theorem premisePaths_zero (x : U ⟶ finitePower (T).left 0) : premisePaths lists R 0 x = emptyPath lists R U := by
  apply (cancel_mono (underlyingPath lists R)).mp
  rw [premisePaths_path, emptyPath_path]
  rfl

@[simp] theorem premisePaths_one (x : U ⟶ finitePower (T).left 1) : premisePaths lists R 1 x = proofFromEmpty lists R x := by
  apply (cancel_mono (underlyingPath lists R)).mp
  rw [premisePaths_path, proofFromEmpty_path]
  rfl

theorem premisePaths_succ (n : ℕ) (x : U ⟶ finitePower (T).left (n+2)) :
    premisePaths lists R (n+2) x = joinPaths lists R (premisePaths lists R (n+1) (x ≫ prod.fst)) (proofFromEmpty lists R (x ≫ prod.snd)) := by
  apply (cancel_mono (underlyingPath lists R)).mp
  rw [premisePaths_path, joinPaths_path]
  unfold argumentsPath
  apply compose_congr
  · exact (premisePaths_path lists R (n+1) (x ≫ prod.fst)).symm
  · congr 1
    · exact (congrArg (· ≫ pathTarget lists R) (premisePaths_path lists R (n+1) (x ≫ prod.fst)).symm).trans
        (Category.assoc _ _ _)
    · exact (proofFromEmpty_path lists R _).symm
  · change _ ≫ pathTarget lists R = prefixPath lists R _ _ ≫ pathSource lists R
    simp [proofPath_source]

theorem composeProofs_suffix (n : ℕ) (v : U ⟶ (L).algebra.carrier) (x : U ⟶ finitePower (T).left n) :
    (L).withSuffix n v x ≫ composeProofs lists R = joinPaths lists R (v ≫ composeProofs lists R) (premisePaths lists R n x) := by
  induction n with
  | zero => rw [StableListAlgebra.withSuffix_zero, premisePaths_zero, joinPaths_empty]
  | succ n ih =>
    cases n with
    | zero =>
      rw [← concat_premises, premisePaths_one]
      exact composeProofs_snoc lists R v x
    | succ n =>
      rw [StableListAlgebra.withSuffix_succ]
      change (prod.lift ((L).withSuffix (n+1) v (x ≫ prod.fst)) (x ≫ prod.snd) ≫
        (L).concat prod.fst (prod.snd ≫ (L).singleton)) ≫ _ = _
      rw [StableListAlgebra.comp_concat, prod.lift_fst, prod.lift_snd_assoc, composeProofs_snoc, ih,
        premisePaths_succ, joinPaths_assoc]

theorem premisePaths_eq (n : ℕ) (x : U ⟶ finitePower (T).left n) :
    premisePaths lists R n x = (x ≫ premisesWord lists (T).left n) ≫ composeProofs lists R := by
  have h := composeProofs_suffix lists R n ((L).emptyWord U) x
  rw [← concat_premises, StableListAlgebra.empty_concat, composeProofs_nil, empty_joinPaths] at h
  exact h.symm

theorem comp_premisePaths {Z : D} (k : Z ⟶ U) (n : ℕ) (x : U ⟶ finitePower (T).left n) :
    k ≫ premisePaths lists R n x = premisePaths lists R n (k ≫ x) := by simp [premisePaths_eq]

theorem prefixPath_ruleEdge (i : Fin (N+1)) (p : U ⟶ stack (F := F) lists) (x : U ⟶ R.instances i) (v : U ⟶ stack (F := F) lists) :
    prefixPath lists R p (ruleEdge lists R i x v ≫ edgePath _ _ _ _) =
      ruleEdge lists R i x ((lists F).concat p v) ≫ edgePath _ _ _ _ := by
  apply ((prefixMorphism lists R).image_edge _ _ _ _ _ _).trans
  exact congrArg (· ≫ edgePath _ _ _ _) (prefixedEdge_rule lists R i x p v)

end CategoricalEssentialIncompleteness.V46.RuleStackPaths
