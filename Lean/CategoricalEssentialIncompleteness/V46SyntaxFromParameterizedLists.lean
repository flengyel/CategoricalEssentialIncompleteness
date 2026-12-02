module

public import CategoricalEssentialIncompleteness.V46ReindexedNativeSyntax
public import CategoricalEssentialIncompleteness.V46PolynomialConstantFamilies
public import CategoricalEssentialIncompleteness.V46ListNullaryPresentations
public import CategoricalEssentialIncompleteness.V46SignedFirstOrderAdjunction

/-! # Appendix A.1 and the nullary presentations of Theorem 4.7

The initial joint algebra for a finite signature is stable under
parameters. The nullary signature gives the free presentation on an
object of sentence generators.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (A : D) → StableListAlgebra A)
local instance (Q : D) : Regular (Over Q) := RegularSlices.regular Q
local instance (Q : D) : FinitaryExtensive (Over Q) := RegularSlices.finitaryExtensive Q
local instance (Q : D) : PreservesFiniteLimits (constantFamilyFunctor Q) := SliceBaseChangeGeometry.constant_preservesFiniteLimits Q
local instance (Q : D) : PreservesFiniteCoproducts (constantFamilyFunctor Q) := FiniteSorts.constant_preservesFiniteCoproducts Q
attribute [local instance] SequentialReindexing.pullbackPreservesFiniteCoproducts

def syntaxStable (V : D) (σ π : ℕ → D) (d : ℕ) (P : D) :
    IsInitial (SyntaxPolynomial.algebraWithParameters (SyntaxPolynomial.termExpression V σ d)
      (SyntaxPolynomial.formulaExpression V π d) (syntaxAlgebra lists V σ π d) P) :=
  ExpressionImage.initialWithParameters P (ExpressionImage.terms (constantFamilyFunctor P) V σ d)
    (ExpressionImage.formulas (constantFamilyFunctor P) V π d) _
    (nativeSyntaxImageInitial (constantFamilyFunctor P) V σ π (PreservesListAlgebras.constant lists P))

def syntaxFromLists (V : D) (dec : DecidableVariables V) (σ π : ℕ → D) (d : ℕ) : CategoricalSyntax V σ π d :=
  categoricalSyntax lists V dec σ π d (syntaxStable lists V σ π d)

def syntaxPullbackInitial {P Q : D} (g : Q ⟶ P) (V : Over P) (σ π : ℕ → Over P) (d : ℕ) :
    IsInitial (nativeImageAlgebra (Over.pullback g) V σ π (sliceSyntaxAlgebra lists V σ π d)) :=
  nativeSyntaxImageInitial (Over.pullback g) V σ π (PreservesListAlgebras.pullback lists g)

def nullaryFromLists (V : D) (dec : DecidableVariables V) : NullaryPresentations V :=
  nullaryPresentations lists V dec (fun X => syntaxStable lists V (fun _ => ⊥_ D) (fun _ => X) 0)

def adjunctionFromLists (V : D) (dec : DecidableVariables V) :
    (nullaryFromLists lists V dec).functor ⊣ FirstOrderPresentation.sentenceFunctor :=
  (nullaryFromLists lists V dec).adjunction

def signedAdjunctionFromLists (V : D) (dec : DecidableVariables V) :
    SignedFirstOrder.generation (nullaryFromLists lists V dec) ⊣ SignedFirstOrder.extraction (nullaryFromLists lists V dec) :=
  SignedFirstOrder.adjunction (nullaryFromLists lists V dec)

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
