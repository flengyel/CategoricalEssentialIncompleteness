/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PredicateParityPullbacks

/-! # Applications of pullbacks and the partition isomorphism for the parity coproduct -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch FailureOfComposition.ConcreteEvaluator
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
namespace CategoricalEssentialIncompleteness.V46.PredicateInterpretation

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]
variable {A C D : PredicateCategory T} (f : GraphMorphism T A (parityCarrier C D))
example
    (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] :
    Function.Bijective ((functor T M).map (representedArrow T (partitionMorphism T f))) :=
  partition_bijective (T := T) (f := f) (M := M)

example (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (a z : M) :
    relation T (partitionIso T f).inv M a z ↔
      ((evenFiber f.graph).val.Evalb ![a] ∧ z=2*a) ∨
      ((oddFiber f.graph).val.Evalb ![a] ∧ z=2*a+1) :=
  partition_inverse_graph (T := T) (f := f) (M := M) (a := a) (z := z)

end CategoricalEssentialIncompleteness.V46.PredicateInterpretation

open CategoricalEssentialIncompleteness.V46.PredicateInterpretation
#print axioms evenPullback_inclusion
#print axioms oddPullback_inclusion
#print axioms partitionMorphism
#print axioms partitionIso
#print axioms partition_inverse_graph
#print axioms partition_forward_graph
#print axioms partition_inl
#print axioms partition_inr
