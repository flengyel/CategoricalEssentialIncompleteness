module

public import CategoricalEssentialIncompleteness.V46RuleStackInitiality

/-! # Verification of the finite-rule construction from parameterized lists -/

@[expose] public section
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X) {F P : D} {N : ℕ}

example (R : RulePresentation F N) (B : Endofunctor.Algebra R.inference) :
    RuleStackPaths.algebra lists R ⟶ B := RuleStackPaths.evaluationHom lists R B

example (R : RulePresentation F N) : IsInitial (RuleStackPaths.algebra lists R) := RuleStackPaths.initial lists R

local instance (Q : D) : Regular (Over Q) := RegularSlices.regular Q
local instance (Q : D) : FinitaryExtensive (Over Q) := RegularSlices.finitaryExtensive Q

example (X : Over P) : StableListAlgebra X := RuleStackPaths.sliceLists lists P X

example {F : Over P} (R : RulePresentation F N) : IsInitial (RuleStackPaths.sliceAlgebra lists R) :=
  RuleStackPaths.sliceInitial lists R

#print axioms SlicePathLists.stable
#print axioms RuleStackPaths.evaluate_prefix
#print axioms RuleStackPaths.evaluationHom
#print axioms RuleStackPaths.composeProofs_rule
#print axioms RuleStackPaths.evalProof_self
#print axioms RuleStackPaths.evalProof_map
#print axioms RuleStackPaths.initial
#print axioms RuleStackPaths.sliceInitial

end CategoricalEssentialIncompleteness.V46
