/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneIdentityProgramPA
public import CategoricalEssentialIncompleteness.V46KleeneGroundSectionPA

/-! # The fixed identity program and singleton ground equations in PA -/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoricalEssentialIncompleteness.V46
open KleeneEquational.Arithmetic KleeneEquational.PrimeCoordinates
open KleeneEquational.PrimeCoordinates.IdentitySystem

noncomputable section
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (d k j r b : M) : ¬hasContext d (numeralValue k)
    (unaryApplicationNumber 29 (numeralValue j)) r b :=
  no_numeral_application_context d k j r b

example (w : M) : derives (program M) w ↔
    w=program M ∨ ∃ k : M, w=instanceTree (program M) k :=
  derives_iff_instanceTree w

example (x w : M) : firstAccepted (identityIndex : M) x w ↔ w=instanceTree (identityIndex : M) x := by
  rw [← program_value (M := M)]
  exact firstAccepted_iff_instanceTree x w

example : 𝗣𝗔 ⊢ (let G := computationGraph; “∀ x y, !G.val !!identityIndex x y ↔ y=x”) :=
  identity_PA

#print axioms no_numeral_application_context
#print axioms derives_iff_instanceTree
#print axioms accepted_iff_instanceTree
#print axioms firstAccepted_iff_instanceTree
#print axioms identity_PA

example (x y v : M) : computationGraph.val.Evalb ![GroundSection.program x y,x,v] ↔ v=y :=
  GroundSection.evaluation_at x y v

example : 𝗣𝗔 ⊢ GroundSection.evaluationSentence GroundSection.programGraph computationGraph :=
  GroundSection.evaluation_PA

#print axioms GroundSection.least_leaf_of_singleton
#print axioms GroundSection.least_computation
#print axioms GroundSection.evaluation_PA
