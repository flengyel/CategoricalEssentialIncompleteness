/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46NamedNumericalSemantics
public import CategoricalEssentialIncompleteness.V46NamedHilbertQuantifiers

/-! # Identity and absent-variable substitution on the codes of Section 7 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
open CategoricalEssentialIncompleteness.V46.SyntacticLists

namespace CategoricalEssentialIncompleteness.V46.NamedPlainSemantics
open SyntacticSyntax NamedPostfixEncoding ConcreteNamedSubstitution
variable (σ π : ℕ → Carrier) (d : ℕ)
local notation "X" => (Postfix.plainCarrier false (termPolynomial σ d) (formulaPolynomial π d) : PredicateCategory 𝗣𝗔)
local notation "Y" => (Postfix.plainCarrier true (termPolynomial σ d) (formulaPolynomial π d) : PredicateCategory 𝗣𝗔)
local notation "varWord" => (fun x => termCode (NamedFiniteSyntax.Term.var x : NamedFiniteSyntax.Term (Symbols σ) d))

theorem term_code_identity (x : ℕ) (r : Obj 𝗣𝗔 ℕ X) :
    substitutionResult variableCarrier σ π d x (varWord x) r.val = r.val := by
  rw [← decodeTerm_code σ π d r,substitutionResult_termCode,NamedHilbertQuantifiers.term_substitute_self]

theorem formula_code_identity (x : ℕ) (φ : Obj 𝗣𝗔 ℕ Y) :
    substitutionResult variableCarrier σ π d x (varWord x) φ.val = ok φ.val := by
  rw [← decodeFormula_code σ π d φ,substitutionResult_formulaCode,NamedHilbertQuantifiers.formula_substitute_self]
  rfl

theorem term_code_absent (x : ℕ) (t r : Obj 𝗣𝗔 ℕ X)
    (h : member x (freeVariables variableCarrier σ π d r.val) = 0) :
    substitutionResult variableCarrier σ π d x t.val r.val = r.val := by
  rw [← decodeTerm_code σ π d r,freeVariables_termCode,member_pack_eq_zero] at h
  rw [numerical_termSubstitution_result,NamedFiniteSyntax.Term.substitute_absent _ _ _ h,decodeTerm_code]

theorem formula_code_absent (x : ℕ) (t : Obj 𝗣𝗔 ℕ X) (φ : Obj 𝗣𝗔 ℕ Y)
    (h : member x (freeVariables variableCarrier σ π d φ.val) = 0) :
    substitutionResult variableCarrier σ π d x t.val φ.val = ok φ.val := by
  rw [← decodeFormula_code σ π d φ,freeVariables_formulaCode,member_pack_eq_zero] at h
  rw [numerical_substitution_result,NamedFiniteSyntax.Formula.substitute_absent _ _ _ h]
  simp only [optionCode_some,decodeFormula_code,ok]

end CategoricalEssentialIncompleteness.V46.NamedPlainSemantics
