/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PrintedCodeSubstitution
public import CategoricalEssentialIncompleteness.V46PrintedSubstitutionTagGraph

/-! # Formula substitution on accepted and malformed printed words

Proposition 6.7 specifies the success bit on every numerical input. In the word
for ∀x (x = x), the binder matches the substitution variable. An empty replacement
still makes the public substitution and its success bit zero.
-/

@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding
open NamedPostfixEncoding ConcreteNamedSubstitution

variable (σ π : ℕ → Carrier) (d : ℕ)

theorem formulaSubstitutionTag_primrec :
    Primrec (fun p : ℕ × ℕ × ℕ => formulaSubstitutionTag σ π d p.1 p.2.1 p.2.2) :=
  PrintedSubstitutionTag.tag_primrec variableCarrier σ π d

theorem formulaSubstitutionTag_graph (b x t z : ℕ) :
    (PrintedSubstitutionTag.tagGraph variableCarrier σ π d).val.Evalb ![b,x,t,z] ↔
      b = formulaSubstitutionTag σ π d x t z :=
  PrintedSubstitutionTag.tagGraph_eval variableCarrier σ π d b x t z

/-- The tag detects success of the public result on every numerical code, even when the
symbol predicates omit one of the numerical labels. -/
theorem formulaSubstitutionTag_one_iff_on_all_words (x t z : ℕ) :
    formulaSubstitutionTag σ π d x t z = 1 ↔ π₂ (substituteFormula σ π d x t z) = 1 := by
  by_cases h : PrintedSubstitutionTag.Parses variableCarrier σ π d false t ∧
      PrintedSubstitutionTag.Parses variableCarrier σ π d true z
  · let q := substitutionResult variableCarrier σ π d x (toPolynomialWord d t) (toPolynomialWord d z)
    have hw : π₂ (writeOption d q) = π₂ q := by
      by_cases hv : π₂ q = 1 <;> simp [writeOption, ok, hv]
    have he : substituteFormula σ π d x t z = writeOption d q := ite_eq_left h
    rw [he, hw]
    exact PrintedSubstitutionTag.tag_one_iff_success_on_parsed variableCarrier σ π d x t z h.1 h.2
  · simp [formulaSubstitutionTag, PrintedSubstitutionTag.tag, substituteFormula, h, pi₂_zero]

theorem empty_replacement_at_equal_binder :
    let A := variableCarrier
    let symbols := fun _ : ℕ => A
    let φ : NamedFiniteSyntax.Formula (Symbols symbols) (Symbols symbols) 0 := .equal (.var 0) (.var 0)
    let body := formulaCode φ
    let word := constructor true (formulaShape A symbols 0) ⟪⟪(0 : ℕ),body⟫,1⟫
    π₂ (substitutionResult A symbols symbols 0 0 0 word) = 1 ∧
      formulaSubstitutionTag symbols symbols 0 0 0 (fromPolynomialWord 0 word) = 0 ∧
      substituteFormula symbols symbols 0 0 0 (fromPolynomialWord 0 word) = 0 := by
  let s := fun _ : ℕ => variableCarrier
  let φ : NamedFiniteSyntax.Formula (Symbols s) (Symbols s) 0 := .equal (.var 0) (.var 0)
  let f := constructor true (formulaShape variableCarrier s 0) ⟪⟪(0 : ℕ),formulaCode φ⟫,1⟫
  have h := substituteFormula_empty_replacement s s 0 0 (fromPolynomialWord 0 f)
  exact ⟨PrintedSubstitutionTag.empty_replacement_counterexample.1, h.2, h.1⟩

example (x t z : ℕ) (ht : (printedCarrier d variableCarrier σ π false).val.Evalb ![t])
    (hz : (printedCarrier d variableCarrier σ π true).val.Evalb ![z]) :
    formulaSubstitutionTag σ π d x t z = 1 ↔ π₂ (substituteFormula σ π d x t z) = 1 :=
  formulaSubstitutionTag_one_iff σ π d x t z ht hz

example (x t z : ℕ) (hz : ¬ PrintedSubstitutionTag.Parses variableCarrier σ π d true z) :
    substituteFormula σ π d x t z = 0 :=
  substituteFormula_of_malformed σ π d x t z (Or.inr hz)

#print axioms variableWord_member
#print axioms substituteFormula_on_words
#print axioms substituteFormula_of_malformed
#print axioms formulaSubstitutionTag_of_malformed
#print axioms substituteFormula_empty_replacement
#print axioms formulaSubstitutionTag_one_iff
#print axioms formulaSubstitutionTag_primrec
#print axioms formulaSubstitutionTag_graph
#print axioms PrintedSubstitutionTag.parses_signature
#print axioms PrintedSubstitutionTag.unrestricted_carrier_iff_parses
#print axioms PrintedSubstitutionTag.tag_one_iff_success_on_parsed
#print axioms formulaSubstitutionTag_one_iff_on_all_words
#print axioms empty_replacement_at_equal_binder
#print axioms formula_identity
#print axioms formula_absent

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
