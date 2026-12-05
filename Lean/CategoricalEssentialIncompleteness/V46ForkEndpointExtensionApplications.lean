/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ForkEndpointExtension

/-! # Applications of consistent extensions at one propositional endpoint -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace CategoricalEssentialIncompleteness.LocalConnectedness.ForkSyntax

open EffectiveFork
open CategoricalEssentialIncompleteness.V46.ForkAxiomClosure
open EnumerableCarriers (support)

example (i : Bool) (A : Set ℕ) (hA : REPred (· ∈ A))
    (hext : support (endpointTheory i categoricalTheory) ⊆ theoremCodes A)
    (hc : ∀ p : Formula, ¬(Derives A p ∧ Derives A (.neg p))) :
    ∃ k : ℕ, ¬Derives A (.atom k) ∧ ¬Derives A (.neg (.atom k)) :=
  axiomExtension_undecided_via_family (i := i) (A := A) (hA := hA) (hext := hext) (hc := hc)

end CategoricalEssentialIncompleteness.LocalConnectedness.ForkSyntax

open CategoricalEssentialIncompleteness.LocalConnectedness.EffectiveFork
open CategoricalEssentialIncompleteness.LocalConnectedness.ForkSyntax
#print axioms closed_of_le
#print axioms enlargeLeft_components
#print axioms enlargeRight_components
#print axioms enlargeLeft_consistent
#print axioms enlargeRight_consistent
#print axioms consistentFamilyAtEndpoint
#print axioms familyAtAxiomExtension
#print axioms axiomExtension_undecided_via_family
