module

public import CategoricalEssentialIncompleteness.V46RuleStackPrefix

/-! # The algebra of paths from the empty stack to a singleton

For an ordered tuple of derivations, perform the premise paths in order,
prefixing each by the conclusions already established. Follow the tuple by
the rule edge at the empty prefix.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.RuleStackPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X) {F : D} {N : ℕ} (R : RulePresentation F N)
variable {U : D}

/-- Forget the judgment indexing a derivation and keep its path. -/
def proofPath : (derivations lists R).left ⟶ path lists R := pullback.fst _ _

@[reassoc] theorem proofPath_source :
    proofPath lists R ≫ pathSource lists R = (lists F).emptyWord _ := by
  have h := congrArg (· ≫ prod.fst) (pullback.condition (f := InternalGraphPaths.endpoints
    (lists (∐ (edge lists R))) (lists (stack (F := F) lists)) (source lists R) (target lists R))
    (g := prod.lift (terminal.from F ≫ (lists F).algebra.nil) (lists F).singleton))
  simpa [proofPath, pathSource, InternalGraphPaths.source, StableListAlgebra.emptyWord, derivations] using h

@[reassoc] theorem proofPath_target :
    proofPath lists R ≫ pathTarget lists R = (derivations lists R).hom ≫ (lists F).singleton := by
  have h := congrArg (· ≫ prod.snd) (pullback.condition (f := InternalGraphPaths.endpoints
    (lists (∐ (edge lists R))) (lists (stack (F := F) lists)) (source lists R) (target lists R))
    (g := prod.lift (terminal.from F ≫ (lists F).algebra.nil) (lists F).singleton))
  simpa [proofPath, pathTarget, InternalGraphPaths.target, derivations] using h

/-- Stack all derivations in an ordered tuple, starting at the empty stack. -/
def argumentsPath (n : ℕ) (x : U ⟶ finitePower (derivations lists R).left n) :
    {p : U ⟶ path lists R // p ≫ pathSource lists R = (lists F).emptyWord U ∧
      p ≫ pathTarget lists R = x ≫ finitePowerMap (derivations lists R).hom n ≫ premisesWord lists F n} :=
  match n with
  | 0 => ⟨(lists F).emptyWord U ≫ InternalGraphPaths.identityPath _ _ _ _, by
      simp [pathSource, pathTarget, finitePowerMap, premisesWord, StableListAlgebra.emptyWord]
      exact congrArg (· ≫ (lists F).algebra.nil) (terminalIsTerminal.hom_ext _ _)⟩
  | 1 => ⟨x ≫ proofPath lists R, by
      simp [proofPath_source, proofPath_target, finitePowerMap, premisesWord, StableListAlgebra.emptyWord]
      rw [← Category.assoc]
      exact congrArg (· ≫ (lists F).algebra.nil) (terminalIsTerminal.hom_ext _ _)⟩
  | k + 2 => by
    let u := argumentsPath (k+1) (x ≫ prod.fst)
    let s := u.1 ≫ pathTarget lists R
    let q := prefixPath lists R s ((x ≫ prod.snd) ≫ proofPath lists R)
    have he : u.1 ≫ pathTarget lists R = q ≫ pathSource lists R := by
      simp [q, proofPath_source, s]
    refine ⟨InternalGraphPaths.compose _ _ _ _ u.1 q he, ?_, ?_⟩
    · exact (InternalGraphPaths.compose_source _ _ _ _ _ _ _).trans u.2.1
    · rw [InternalGraphPaths.compose_target]
      simp only [q, prefixPath_target, s, u.2.2, Category.assoc, proofPath_target]
      simp [finitePowerMap, premisesWord, StableListAlgebra.concat, prod.comp_lift_assoc]

/-- Apply a rule instance to the derivations of its premises. -/
def rulePath (i : Fin (N+1)) :
    R.ruleObject (derivations lists R) i ⟶ (derivations lists R).left := by
  let X := R.ruleObject (derivations lists R) i
  let r : X ⟶ R.instances i := pullback.fst _ _
  let t : X ⟶ finitePower (derivations lists R).left i := pullback.snd _ _
  let h : r ≫ R.premises i = t ≫ finitePowerMap (derivations lists R).hom i := pullback.condition
  let p := argumentsPath lists R i t
  let e : X ⟶ ∐ (edge lists R) := prod.lift r ((lists F).emptyWord X) ≫ Sigma.ι (edge lists R) i
  let q : X ⟶ path lists R := e ≫ InternalGraphPaths.edgePath _ _ _ _
  have hs : q ≫ pathSource lists R = r ≫ R.premises i ≫ premisesWord lists F i := by
    simp [q, e, InternalGraphPaths.edgePath, pathSource, InternalGraphPaths.source,
      InternalGraphPaths.lift_endpoints_assoc]
  have ht : q ≫ pathTarget lists R = r ≫ R.conclusion i ≫ (lists F).singleton := by
    simp [q, e, InternalGraphPaths.edgePath, pathTarget, InternalGraphPaths.target,
      InternalGraphPaths.lift_endpoints_assoc]
  have hcomp : p.1 ≫ pathTarget lists R = q ≫ pathSource lists R := by
    rw [p.2.2, hs, ← Category.assoc, ← h, Category.assoc]
  let result := InternalGraphPaths.compose _ _ _ _ p.1 q hcomp
  refine pullback.lift result (r ≫ R.conclusion i) (prod.hom_ext ?_ ?_)
  · change (result ≫ _) ≫ prod.fst = _
    rw [Category.assoc]
    change result ≫ pathSource lists R = _
    rw [InternalGraphPaths.compose_source, p.2.1]
    simp [StableListAlgebra.emptyWord]
    rfl
  · change (result ≫ _) ≫ prod.snd = _
    rw [Category.assoc]
    change result ≫ pathTarget lists R = _
    rw [InternalGraphPaths.compose_target, ht]
    simp

@[simp, reassoc] theorem rulePath_conclusion (i : Fin (N+1)) :
    rulePath lists R i ≫ (derivations lists R).hom = R.ruleConclusion (derivations lists R) i :=
  pullback.lift_snd _ _ _

/-- The inference algebra on paths from the empty stack to a singleton. -/
def algebra : Endofunctor.Algebra R.inference where
  a := derivations lists R
  str := Over.homMk (Sigma.desc (rulePath lists R)) (by
    apply Sigma.hom_ext
    intro i
    simp only [Sigma.ι_comp_desc_assoc, rulePath_conclusion]
    exact (Sigma.ι_comp_desc _ _).symm)

end CategoricalEssentialIncompleteness.V46.RuleStackPaths
