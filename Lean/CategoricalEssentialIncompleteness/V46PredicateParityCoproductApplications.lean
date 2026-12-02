/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PredicateParityCoproduct

/-! # Applications of the even and odd coproduct of two arithmetic predicates -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch FailureOfComposition.ConcreteEvaluator
open FailureOfComposition.CodedObjectMembership
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
namespace CategoricalEssentialIncompleteness.V46.PredicateInterpretation

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]

section Fibers

variable {T} {A C D : PredicateCategory T} (f : GraphMorphism T A (parityCarrier C D))
variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

omit [𝗣𝗔 ⪯ T] in
example (x : M) : A.val.Evalb ![x] ↔
    (evenFiber f.graph).val.Evalb ![x] ∨ (oddFiber f.graph).val.Evalb ![x] :=
  parity_fibers_cover (f := f) (M := M) (x := x)

omit [𝗣𝗔 ⪯ T] in

example (x : M) :
    ¬ ((evenFiber f.graph).val.Evalb ![x] ∧ (oddFiber f.graph).val.Evalb ![x]) :=
  parity_fibers_disjoint (f := f) (M := M) (x := x)

end Fibers

end CategoricalEssentialIncompleteness.V46.PredicateInterpretation

#print axioms CategoricalEssentialIncompleteness.V46.PredicateInterpretation.parityCarrier_eval
#print axioms CategoricalEssentialIncompleteness.V46.PredicateInterpretation.parityIso
#print axioms CategoricalEssentialIncompleteness.V46.PredicateInterpretation.parityIsColimit
#print axioms CategoricalEssentialIncompleteness.V46.PredicateInterpretation.parity_inl
#print axioms CategoricalEssentialIncompleteness.V46.PredicateInterpretation.parity_inr
#print axioms CategoricalEssentialIncompleteness.V46.PredicateInterpretation.parity_fibers_cover
#print axioms CategoricalEssentialIncompleteness.V46.PredicateInterpretation.parity_fibers_disjoint
#print axioms CategoricalEssentialIncompleteness.V46.PredicateInterpretation.evenFiber_iff_pullback
#print axioms CategoricalEssentialIncompleteness.V46.PredicateInterpretation.oddFiber_iff_pullback
