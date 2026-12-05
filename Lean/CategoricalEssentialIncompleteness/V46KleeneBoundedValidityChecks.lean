/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedValidity

/-! # Types of the valid-computation predicate and its zero-default reader -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedValidity
open KleeneEquational.Arithmetic
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example : 𝚺₀.Semisentence 1 := valid
example : 𝚺₀.Semisentence 2 := output

example (h : M) : valid.val.Evalb ![h] ↔ ∃ z x : M, firstAccepted z x h := valid_eval h
example (h : M) : ∃! y : M, output.val.Evalb ![h,y] := output_unique h
example (e x h y : M) (hw : firstAccepted e x h) :
    output.val.Evalb ![h,y] ↔ rawOutputGraph.val.Evalb ![h,y] := output_at hw y
example (h y : M) (hu : ∀ e x : M, ¬firstAccepted e x h) :
    output.val.Evalb ![h,y] ↔ y=0 :=
  output_invalid (fun ⟨e,x,hh⟩ => hu e x hh) y
example : 𝗣𝗔 ⊢ validityLaws := validity_PA

#print axioms table_at
#print axioms slice
#print axioms system_for
#print axioms valid_eval
#print axioms output_at
#print axioms output_invalid
#print axioms output_unique
#print axioms validity_PA

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedValidity
