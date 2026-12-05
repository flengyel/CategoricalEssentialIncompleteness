/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PrintedSubstitutionTag

/-! # Applications of the numerical substitution tag of Proposition 6.7 -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.PrintedSubstitutionTag

open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding SyntacticSyntax.NatVectors
open SyntaxLabelRecords SyntaxLabelRecords.Constructor ConcreteNamedSubstitution
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (V : Carrier) (σ π : ℕ → Carrier) (d : ℕ)

example (x t φ : M)
    (h : ¬ Parses V σ π d false t ∨ ¬ Parses V σ π d true φ) : tag V σ π d x t φ = 0 :=
  tag_on_ill_formed_input (V := V) (σ := σ) (π := π) (d := d) (x := x)
    (t := t) (φ := φ) (h := h)

example (x t φ : M)
    (ht : (printedCarrier d V σ π false).val.Evalb ![t])
    (hφ : (printedCarrier d V σ π true).val.Evalb ![φ]) :
    tag V σ π d x t φ = 1 ↔
      π₂ (substitutionResult V σ π d x (toPolynomialWord d t) (toPolynomialWord d φ)) = 1 :=
  tag_one_iff_success_on_carriers (V := V) (σ := σ) (π := π) (d := d) (x := x)
    (t := t) (φ := φ) (ht := ht) (hφ := hφ)

end CategoricalEssentialIncompleteness.V46.PrintedSubstitutionTag

open CategoricalEssentialIncompleteness.V46.PrintedSubstitutionTag
#print axioms parses_of_member
#print axioms tag_primrec
#print axioms tag_on_carriers
#print axioms tag_on_ill_formed_input
#print axioms tag_one_iff_success_on_carriers
#print axioms empty_replacement_counterexample
