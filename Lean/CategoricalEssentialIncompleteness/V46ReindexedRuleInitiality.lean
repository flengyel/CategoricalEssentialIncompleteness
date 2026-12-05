module

public import CategoricalEssentialIncompleteness.V46RulePathConstructorComparison
public import CategoricalEssentialIncompleteness.V46SequentialReindexing

/-! # Reindexing the initial finite-rule algebra

A functor preserving finite limits, finite coproducts, and lists carries
the path algebra to the path algebra of the mapped rules. Since the
comparison commutes with all constructors, it preserves initiality,
including for an independently chosen initial algebra. Pullback between
arbitrary slices is such a functor.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.RuleStackBaseChange
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [Regular C] [FinitaryExtensive C] [Regular D] [FinitaryExtensive D]
variable {K : C ⥤ D} [PreservesFiniteLimits K] [PreservesFiniteCoproducts K]
variable {L : (X : C) → StableListAlgebra X} {M : (Y : D) → StableListAlgebra Y}
variable (h : PreservesListAlgebras K L M) {F : C} {N : ℕ} (R : RulePresentation F N)

def initial (B : Endofunctor.Algebra R.inference) (hi : IsInitial B) :
    IsInitial (FiniteInferenceEvaluation.algebra K R B) := by
  let H := RuleStackPaths.algebra L R
  let j := (RuleStackPaths.initial L R).uniqueUpToIso hi
  let ht := (RuleStackPaths.initial M (FiniteRuleTransport.mappedRules K R)).ofIso (algebraIso h R).symm
  apply ht.ofIso
  refine Endofunctor.Algebra.isoMk ((Over.post K).mapIso ((Endofunctor.Algebra.forget _).mapIso j)) ?_
  exact (AlgebraEvaluation.hom_condition_iff (Over.post K) (FiniteInferenceEvaluation.comparison K R)
    H B j.hom.f).mpr (congrArg (fun f => (Over.post K).map f) j.hom.h)

variable (lists : (X : C) → StableListAlgebra X)
local instance (Q : C) : Regular (Over Q) := RegularSlices.regular Q
local instance (Q : C) : FinitaryExtensive (Over Q) := RegularSlices.finitaryExtensive Q
local instance (Q : C) : PreservesFiniteLimits (constantFamilyFunctor Q) := SliceBaseChangeGeometry.constant_preservesFiniteLimits Q
local instance (Q : C) : PreservesFiniteCoproducts (constantFamilyFunctor Q) := FiniteSorts.constant_preservesFiniteCoproducts Q
attribute [local instance] SequentialReindexing.pullbackPreservesFiniteCoproducts

/-- An independently chosen initial algebra remains initial after adjoining any parameter. -/
def constantInitial (P : C) (B : Endofunctor.Algebra R.inference) (hi : IsInitial B) :
    IsInitial (FiniteInferenceEvaluation.algebra (constantFamilyFunctor P) R B) :=
  initial (PreservesListAlgebras.constant lists P) R B hi

/-- An arbitrary base morphism preserves the initial algebra, with the
ordered powers and rule objects of the new slice. -/
def pullbackInitial {P Q : C} (g : Q ⟶ P) {F : Over P} (R : RulePresentation F N)
    (B : Endofunctor.Algebra R.inference) (hi : IsInitial B) :
    IsInitial (FiniteInferenceEvaluation.algebra (Over.pullback g) R B) :=
  initial (PreservesListAlgebras.pullback lists g) R B hi

end CategoricalEssentialIncompleteness.V46.RuleStackBaseChange
