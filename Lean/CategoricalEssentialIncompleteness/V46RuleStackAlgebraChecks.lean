module

public import CategoricalEssentialIncompleteness.V46RuleStackEvaluation

/-! # Checks for the graph of rule instances and its path algebra -/

@[expose] public section
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.RuleStackAlgebraChecks
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X) {F : D} {N : ℕ}
variable (R : RulePresentation F N) (B : Endofunctor.Algebra R.inference)

example {A : D} (p : A ⟶ F) (n : ℕ) :
    IsPullback ((lists A).appendSuffix n) (prod.map ((lists A).mapEntries (lists F) p) (finitePowerMap p n))
      ((lists A).mapEntries (lists F) p) ((lists F).appendSuffix n) :=
  (lists A).mapEntries_suffix_pullback (lists F) p n

example : Endofunctor.Algebra R.inference := RuleStackPaths.algebra lists R

example (i : Fin (N+1)) :
    RuleStackPaths.rulePath lists R i ≫ (RuleStackPaths.derivations lists R).hom =
      R.ruleConclusion (RuleStackPaths.derivations lists R) i := RuleStackPaths.rulePath_conclusion lists R i

example (i : Fin (N+1)) :
    RuleStackPaths.edgeAction lists R B i ≫ (lists B.a.left).mapEntries (lists F) B.a.hom =
      pullback.fst _ _ ≫ Sigma.ι (RuleStackPaths.edge lists R) i ≫ RuleStackPaths.target lists R :=
  RuleStackPaths.edgeAction_target lists R B i

example : RuleStackPaths.derivations lists R ⟶ B.a := RuleStackPaths.evaluation lists R B

example : RuleStackPaths.resultWord lists R B = RuleStackPaths.evalProof lists R B ≫ (lists B.a.left).singleton :=
  RuleStackPaths.resultWord_singleton lists R B

#print axioms StableListAlgebra.mapEntries_suffix_pullback
#print axioms InternalGraphPaths.Action.actPath_unique
#print axioms RuleStackPaths.algebra
#print axioms RuleStackPaths.evaluation

end CategoricalEssentialIncompleteness.V46.RuleStackAlgebraChecks
