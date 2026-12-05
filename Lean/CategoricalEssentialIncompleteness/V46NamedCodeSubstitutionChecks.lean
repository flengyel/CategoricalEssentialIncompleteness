/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46NamedCodeSubstitution

/-! # Numerical identity and absence equations at accepted standard codes -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoricalEssentialIncompleteness.V46
open SyntacticPredicates SyntacticLists SyntacticSyntax NamedPostfixEncoding ConcreteNamedSubstitution
open NamedPlainSemantics
variable (σ π : ℕ → Carrier) (d x : ℕ)
local notation "X" => (Postfix.plainCarrier false (termPolynomial σ d) (formulaPolynomial π d) : PredicateCategory 𝗣𝗔)
local notation "Y" => (Postfix.plainCarrier true (termPolynomial σ d) (formulaPolynomial π d) : PredicateCategory 𝗣𝗔)
local notation "varWord" => termCode (NamedFiniteSyntax.Term.var x : NamedFiniteSyntax.Term (Symbols σ) d)

example (r : Obj 𝗣𝗔 ℕ X) : substitutionResult variableCarrier σ π d x varWord r.val = r.val :=
  term_code_identity σ π d x r

example (φ : Obj 𝗣𝗔 ℕ Y) : substitutionResult variableCarrier σ π d x varWord φ.val = ok φ.val :=
  formula_code_identity σ π d x φ

example (t r : Obj 𝗣𝗔 ℕ X) (h : member x (freeVariables variableCarrier σ π d r.val) = 0) :
    substitutionResult variableCarrier σ π d x t.val r.val = r.val := term_code_absent σ π d x t r h

example (t : Obj 𝗣𝗔 ℕ X) (φ : Obj 𝗣𝗔 ℕ Y) (h : member x (freeVariables variableCarrier σ π d φ.val) = 0) :
    substitutionResult variableCarrier σ π d x t.val φ.val = ok φ.val := formula_code_absent σ π d x t φ h
