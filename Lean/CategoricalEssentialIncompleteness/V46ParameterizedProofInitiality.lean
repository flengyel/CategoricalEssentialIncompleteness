/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ParameterizedProofInduction
public import CategoricalEssentialIncompleteness.V46SequentialReindexing

/-! # Initiality of derivations in a parameter slice

A construction with stable initiality supplies the same initiality for every
isomorphic choice of initial proof algebra. When sequential colimits commute
with finite limits, the initial chain supplies such a construction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.ParameterizedProofInduction

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {F : D} (K : D) (R : RulePresentation F 2)
local instance : Regular (Over K) := RegularSlices.regular K
local instance : PreservesFiniteLimits (constantFamilyFunctor K) :=
  SliceBaseChangeGeometry.constant_preservesFiniteLimits K
local instance : PreservesFiniteCoproducts (constantFamilyFunctor K) :=
  FiniteSorts.constant_preservesFiniteCoproducts K
local notation "G" => constantFamilyFunctor K

/-- Preservation of the chosen initial proof algebra gives preservation of every
initial proof algebra for the same rule presentation. -/
def initial_of_iso {A B : Endofunctor.Algebra R.inference} (iso : A ≅ B)
    (initial : IsInitial (withParameter K R A)) : IsInitial (withParameter K R B) := by
  apply initial.ofIso
  refine Endofunctor.Algebra.isoMk ((Over.post G).mapIso ((Endofunctor.Algebra.forget _).mapIso iso)) ?_
  exact (AlgebraEvaluation.hom_condition_iff (Over.post G) (FiniteInferenceEvaluation.comparison G R)
    A B iso.hom.f).mpr (congrArg (fun f => (Over.post G).map f) iso.hom.h)

variable [HasColimitsOfShape ℕ D] [PreservesFiniteLimits (colim : (ℕ ⥤ D) ⥤ D)]

/-- The initial-chain construction remains initial in the slice over any list parameter. -/
def initial_of_sequential (B : Endofunctor.Algebra R.inference) (initial : IsInitial B) :
    IsInitial (withParameter K R B) := by
  let := SequentialReindexing.constantPreservesSequential K
  let := SequentialSliceColimits.sliceColimPreservesFiniteLimits D K
  let A := SequentialSyntaxRules.inferenceInitial R
  apply initial_of_iso K R (A.2.uniqueUpToIso initial)
  exact SequentialReindexing.mappedInferenceInitial G R

end CategoricalEssentialIncompleteness.V46.ParameterizedProofInduction
