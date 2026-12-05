module

public import CategoricalEssentialIncompleteness.V46ChosenSyntaxReindexing
public import CategoricalEssentialIncompleteness.V46InitialAtomAssignment

/-! # The syntax criterion and Theorem 4.7 at the list hypothesis -/

@[expose] public section
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (A : D) → StableListAlgebra A) (V : D) (dV : DecidableVariables V)
variable (σ π : ℕ → D) (d : ℕ) (P : D)

example : IsInitial (SyntaxPolynomial.algebraWithParameters (SyntaxPolynomial.termExpression V σ d)
    (SyntaxPolynomial.formulaExpression V π d) (syntaxAlgebra lists V σ π d) P) := syntaxStable lists V σ π d P

example : CategoricalSyntax V σ π d := syntaxFromLists lists V dV σ π d

example : NullaryPresentations V := nullaryFromLists lists V dV

example :
    SignedFirstOrder.generation (nullaryFromLists lists V dV) ⊣ SignedFirstOrder.extraction (nullaryFromLists lists V dV) :=
  signedAdjunctionFromLists lists V dV

local notation "Free" => nullaryFromLists lists V dV

example (A : SignedFirstOrder.Pair Free) :
    IsInitial (StructuredArrow.mk ((signedAdjunctionFromLists lists V dV).unit.app A) :
      StructuredArrow A (SignedFirstOrder.extraction Free)) :=
  SignedFirstOrder.initialAssignment Free A

example (X : D) (T : FirstOrderPresentation V) (f : X ⟶ T.syntaxData.sentenceObject) :
    ∃! σ : ((Free).presentation X).Translation T,
      NullaryInterpretation.atomSentence ((Free).syntaxData X) ≫ σ.sentence = f :=
  SignedFirstOrder.exists_unique_translation Free T f

section Pullback
local instance (S : D) : Regular (Over S) := RegularSlices.regular S
local instance (S : D) : FinitaryExtensive (Over S) := RegularSlices.finitaryExtensive S
attribute [local instance] SequentialReindexing.pullbackPreservesFiniteCoproducts

example {P Q : D} (g : Q ⟶ P) (W : Over P) (functions relations : ℕ → Over P)
    (B : Endofunctor.Algebra (polynomial W functions relations d)) (hi : IsInitial B) :
    IsInitial (nativeImageAlgebra (Over.pullback g) W functions relations B) :=
  chosenPullbackInitial lists g W functions relations d B hi

example {P Q : D} (g : Q ⟶ P) {J : Over P} {n : ℕ} (R : RulePresentation J n)
    (A : Endofunctor.Algebra R.inference) (hi : IsInitial A) :
    IsInitial (FiniteInferenceEvaluation.algebra (Over.pullback g) R A) :=
  RuleStackBaseChange.pullbackInitial lists g R A hi

end Pullback

#print axioms TwoSortedSyntaxRules.imageStructure_term
#print axioms TwoSortedSyntaxRules.imageStructure_formula
#print axioms TwoSortedSyntaxRules.nativeSyntaxImageInitial
#print axioms TwoSortedSyntaxRules.chosenPullbackInitial
#print axioms TwoSortedSyntaxRules.syntaxStable
#print axioms TwoSortedSyntaxRules.syntaxFromLists
#print axioms TwoSortedSyntaxRules.syntaxPullbackInitial
#print axioms TwoSortedSyntaxRules.nullaryFromLists
#print axioms TwoSortedSyntaxRules.adjunctionFromLists
#print axioms TwoSortedSyntaxRules.signedAdjunctionFromLists

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
