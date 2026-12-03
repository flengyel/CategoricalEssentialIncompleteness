/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneWitnessGuard

/-! # The primitive-recursive witness test and the equations for every default -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.WitnessGuard

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e x y : M) :
    UniformTrace.graph.val.Evalb ![e,x,y] ↔ ∀ d : M, value.Evalb ![y,d,e,x] := every_default e x y

example : 𝗣𝗔 ⊢ equations UniformTrace.graph value guardGraph checkGraph := equations_PA

#print axioms value_unique
#print axioms checkValue_primrec
#print axioms principal_equation
#print axioms positive_equation
#print axioms every_default
#print axioms equations_PA

end CategoricalEssentialIncompleteness.V46.KleeneEquational.WitnessGuard
