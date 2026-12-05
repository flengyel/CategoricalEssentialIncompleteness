module
public import CategoricalEssentialIncompleteness.V46PairedTreeStackPaths
public import CategoricalEssentialIncompleteness.V46NumericalRulePaths
public import CategoricalEssentialIncompleteness.V46MillerRulePaths

/-! # Rule paths for the syntactic, numerical and uniform oracle presentations -/
@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition.ConcreteEvaluator
open CategoricalEssentialIncompleteness.V46

namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.StackPaths
open SyntacticPredicates SyntacticLists Traversal
variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] {J : PredicateCategory T} {N : ℕ}
variable (R : RulePresentation J N)

example : T ⊢ “∀ d, !(printed T R).val d ↔ ∃ p, !(eventualGraph (recordIndex T R)).val d p” :=
  record_domain T R

example : T ⊢ “∀ p, !((paths T R).left).val p ↔ ∃ d, !(eventualGraph (readIndex T R)).val p d” :=
  read_domain T R

example : T ⊢ “∀ d p, !(eventualGraph (recordIndex T R)).val d p ↔
    !(eventualGraph (readIndex T R)).val p d” := inverse_programs T R

example : (codeIso T R).hom ≫ (paths T R).hom = representedArrow T (rootConclusion T R) :=
  conclusion_square T R

#print axioms node_record
#print axioms record_lower
#print axioms inverse_programs
end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.StackPaths

namespace CategoricalEssentialIncompleteness.V46.NumericalDerivation.PairedCodes.Paths
variable {J : NumericalTuples.Object} {N : ℕ} (R : RulePresentation J N)

example (d p : ℕ) : p ∈ recordProgram R d ↔ d ∈ readProgram R p := inverse_programs R d p

example : (codeIso R).hom ≫ (RuleStackPaths.derivations NumericalStableLists.stableListAlgebra R).hom =
    conclusion R := conclusion_square R

#print axioms record_partrec
#print axioms read_partrec
#print axioms paired_node
#print axioms decoded_rule
#print axioms record_lower
end CategoricalEssentialIncompleteness.V46.NumericalDerivation.PairedCodes.Paths

namespace CategoricalEssentialIncompleteness.V46.Miller.RulePaths
variable {P : Uniform.Family} {J : Total.TotalCategory P} {N : ℕ} (R : RulePresentation J N)

example {p q : Bits} (hp : p ∈ P.oracles) (hq : q ∈ P.oracles) (tree path : ℕ) :
    path ∈ OracleProgram.numberedEval (recordIndex R) p tree ↔
    tree ∈ OracleProgram.numberedEval (readIndex R) q path := inverse_programs R hp hq tree path

#print axioms record_domain
#print axioms read_domain
#print axioms conclusion_square
#print axioms record_lower
end CategoricalEssentialIncompleteness.V46.Miller.RulePaths

#print axioms RuleTreePaths.read_edge
#print axioms RuleTreePaths.read_recordAt
#print axioms RuleTreePaths.record_readPrefix
