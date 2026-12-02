module

public import CategoricalEssentialIncompleteness.V46TwoSortedSyntaxInitiality
public import CategoricalEssentialIncompleteness.V46NullaryPresentationAdjunction

/-! # The list constructions in the nullary presentation of Theorem 4.7

For the nullary signature, the general ordered-rule construction proves
initiality of the derivation algebra for every axiom subobject. The
syntax construction provides the two-sorted algebra itself. Its stated
stability under parameters completes the syntax data.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X) (V : D) (decidableVariables : DecidableVariables V)

def categoricalSyntax (σ π : ℕ → D) (d : ℕ)
    (h : ∀ P : D, IsInitial (SyntaxPolynomial.algebraWithParameters (SyntaxPolynomial.termExpression V σ d)
      (SyntaxPolynomial.formulaExpression V π d) (syntaxAlgebra lists V σ π d) P)) : CategoricalSyntax V σ π d where
  decidableVariables := decidableVariables
  algebra := syntaxAlgebra lists V σ π d
  initial := syntaxInitial lists V σ π d
  stable := h
  lists := lists V

def nullaryPresentations
    (h : ∀ (X P : D), IsInitial (SyntaxPolynomial.algebraWithParameters
      (SyntaxPolynomial.termExpression V (fun _ => ⊥_ D) 0) (SyntaxPolynomial.formulaExpression V (fun _ => X) 0)
      (syntaxAlgebra lists V (fun _ => ⊥_ D) (fun _ => X) 0) P)) : NullaryPresentations V where
  syntaxData X := categoricalSyntax lists V decidableVariables (fun _ => ⊥_ D) (fun _ => X) 0 (h X)
  proofs _ _ := RuleStackPaths.algebra lists (_ : RulePresentation _ 2)
  initial _ _ := RuleStackPaths.initial lists _

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
