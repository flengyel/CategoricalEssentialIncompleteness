/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46StandardSeparabilityCounterexample

/-! # Printed statement and axiom checks for Proposition D.3 -/

@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
open CategoricalEssentialIncompleteness.V46.StandardSeparability

example : ∃ C D : Carrier, (𝗣𝗔 ⊢ (∀¹ (∼(C.val ⋏ D.val)))) ∧
    (∀ n : ℕ, ¬ C.val.Evalb ![n]) ∧ (∀ n : ℕ, ¬ D.val.Evalb ![n]) ∧
    Inseparable (predicateIdem 𝗣𝗔 C) (predicateIdem 𝗣𝗔 D) :=
  standard_separability_counterexample

#print axioms FFL.FirstOrder.Arithmetic.consistent_unprovable
#print axioms guardExtension_consistent
#print axioms guard_nat
#print axioms guard_ext
#print axioms standard_guard_zero
#print axioms map_predicate
#print axioms predicate_top
#print axioms extension_guard_top
#print axioms guarded_inseparable
#print axioms empty_image_inseparable
#print axioms conjunction_idem
#print axioms standard_separability_counterexample
#print axioms guard_reflexive_standard_domains
#print axioms guard_reflexive_disjoint_iff_absence
#print axioms guard_reflexive_disjoint_unprovable
