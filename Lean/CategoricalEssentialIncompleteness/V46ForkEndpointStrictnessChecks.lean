/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ForkEndpointStrictness

/-! # Endpoint and subobject strictness after Proposition 10.8 -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.ForkErasureWitness
open ForkInternalIncompleteness (A B)
open ForkErasureClosure ForkFirstOrderErasure ForkDerivation.Diagram

example (i : Bool) : witness i ∈ erasedEndpoint i ∧ witness i ∉ ForkEndpointSentences.theorems i :=
  ⟨witness_in_erasedEndpoint i, witness_not_theorem i⟩

example (i : Bool) : ForkEndpointSentences.theorems i ⊂ erasedEndpoint i := endpoint_strict i

example : sentenceTheory A B < (Subobject.pullback k).obj (propTheory A B) := strict

#print axioms proof_sound
#print axioms endpoint_sound
#print axioms witness_not_theorem
#print axioms endpoint_strict
#print axioms strict

end CategoricalEssentialIncompleteness.V46.ForkErasureWitness
