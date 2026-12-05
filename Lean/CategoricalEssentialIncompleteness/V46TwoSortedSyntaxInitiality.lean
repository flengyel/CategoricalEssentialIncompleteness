module

public import CategoricalEssentialIncompleteness.V46SyntaxInputNaturality
public import CategoricalEssentialIncompleteness.V46AlgebraTransport

/-! # The initial joint term and formula algebra from parameterized lists

The finite rule algebra over the two sorts transports across the
equivalence between sort-indexed families and pairs. The result has
exactly the constructors of Definition A.1, with arbitrary coefficients
at every arity up to the signature bound.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (A : D) → StableListAlgebra A) (V : D) (σ π : ℕ → D) (d : ℕ)

def syntaxAlgebra : Endofunctor.Algebra (polynomial V σ π d) :=
  AlgebraTransport.mappedAlgebra categoryEquivalence (polynomialIso V σ π d)
    (RuleStackPaths.algebra lists (rules V σ π d))

def syntaxInitial : IsInitial (syntaxAlgebra lists V σ π d) :=
  AlgebraTransport.initial categoryEquivalence (polynomialIso V σ π d) _
    (initial lists V σ π d)

local instance (P : D) : Regular (Over P) := RegularSlices.regular P
local instance (P : D) : FinitaryExtensive (Over P) := RegularSlices.finitaryExtensive P

def sliceSyntaxAlgebra {P : D} (V : Over P) (σ π : ℕ → Over P) (d : ℕ) :
    Endofunctor.Algebra (polynomial V σ π d) := syntaxAlgebra (RuleStackPaths.sliceLists lists P) V σ π d

def sliceSyntaxInitial {P : D} (V : Over P) (σ π : ℕ → Over P) (d : ℕ) :
    IsInitial (sliceSyntaxAlgebra lists V σ π d) := syntaxInitial (RuleStackPaths.sliceLists lists P) V σ π d

end CategoricalEssentialIncompleteness.V46.TwoSortedSyntaxRules
