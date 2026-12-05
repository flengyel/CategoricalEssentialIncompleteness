module

public import CategoricalEssentialIncompleteness.V46RuleStackSelfEvaluation
public import CategoricalEssentialIncompleteness.V46RuleEvaluationNaturality
public import CategoricalEssentialIncompleteness.V46StableListsInSlices

/-! # Initial algebras of finite inference rules in an arbitrary starting slice

In a regular extensive category with parameterized lists, paths from the
empty stack to a singleton freely generate the finite inference algebra.
The same construction applies to families over each base.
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

/-- Evaluation is the unique morphism from the path algebra to any inference algebra. -/
def initial : IsInitial (algebra lists R) := by
  apply IsInitial.ofUniqueHom (evaluationHom lists R)
  intro B h
  apply Endofunctor.Algebra.Hom.ext
  apply Over.OverMorphism.ext
  have he := evalProof_map lists R h
  rw [evalProof_self, Category.id_comp] at he
  exact he

local instance (Q : D) : Regular (Over Q) := RegularSlices.regular Q
local instance (Q : D) : FinitaryExtensive (Over Q) := RegularSlices.finitaryExtensive Q

def sliceLists (P : D) (X : Over P) : StableListAlgebra X :=
  SlicePathLists.stable X (lists X.left) (lists P)

/-- The inference algebra of an arbitrary rule presentation in the slice over `P`. -/
def sliceAlgebra {P : D} {F : Over P} (R : RulePresentation F N) : Endofunctor.Algebra R.inference :=
  algebra (sliceLists lists P) R

def sliceInitial {P : D} {F : Over P} (R : RulePresentation F N) : IsInitial (sliceAlgebra lists R) :=
  initial (sliceLists lists P) R

end CategoricalEssentialIncompleteness.V46.RuleStackPaths
