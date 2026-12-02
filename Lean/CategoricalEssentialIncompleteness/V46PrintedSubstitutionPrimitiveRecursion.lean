/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PrintedCodeSubstitution
public import CategoricalEssentialIncompleteness.V46NumericalNamedLiteralAlgorithms

/-! # Primitive recursion for the printed substitution operations

Proposition 8.8 uses finite-arithmetic words in the numerical category.
The coordinate maps for free occurrences, term substitution and optional
formula substitution are primitive recursive on the raw word codes.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped Classical
open CategoricalEssentialIncompleteness.V46 CategoricalEssentialIncompleteness.V46.SyntacticPredicates
open CategoricalEssentialIncompleteness.V46.SyntacticSyntax CategoricalEssentialIncompleteness.V46.SyntacticSyntax.NatVectors
open FailureOfComposition.CodedObjectMembership
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
open SyntaxLabelRecords ConcreteNamedSubstitution NamedPostfixEncoding

variable (σ π : ℕ → Carrier) (d : ℕ)

theorem printed_occurrences_primrec : Primrec (occurrences σ π d) :=
  ExponentialLists.encode_primrec.comp ((freeVariables_primrec variableCarrier σ π d).comp (toWord_primrec d))

theorem writeOption_primrec : Primrec (writeOption d) :=
  Primrec.ite (Primrec.eq.comp pi2_primrec (Primrec.const 1))
    (pair_primrec.comp ((fromWord_primrec d).comp pi1_primrec) (Primrec.const 1)) Primrec.id

private theorem input_primrec : Primrec (fun p : ℕ × ℕ × ℕ =>
    (p.1, toPolynomialWord d p.2.1, toPolynomialWord d p.2.2)) :=
  Primrec.pair Primrec.fst (Primrec.pair ((toWord_primrec d).comp (Primrec.fst.comp Primrec.snd))
    ((toWord_primrec d).comp (Primrec.snd.comp Primrec.snd)))

theorem substituteTerm_primrec :
    Primrec (fun p : ℕ × ℕ × ℕ => substituteTerm σ π d p.1 p.2.1 p.2.2) := by
  have h := (substitutionResult_primrec variableCarrier σ π d).comp (input_primrec d)
  exact Primrec.of_eq ((fromWord_primrec d).comp h) (fun _ => rfl)

theorem substituteFormula_primrec :
    Primrec (fun p : ℕ × ℕ × ℕ => substituteFormula σ π d p.1 p.2.1 p.2.2) := by
  have replacement : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have formula : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have parses := ((PrintedSubstitutionTag.parses_primrec variableCarrier σ π d false).comp replacement).and
    ((PrintedSubstitutionTag.parses_primrec variableCarrier σ π d true).comp formula)
  have result := (substitutionResult_primrec variableCarrier σ π d).comp (input_primrec d)
  exact Primrec.ite parses ((writeOption_primrec d).comp result) (Primrec.const 0)

theorem occurrences_coordinate (V : Carrier) (z : ℕ) :
    occurrences σ π d z =
      ExponentialLists.encode (freeVariables V σ π d (toPolynomialWord d z)) :=
  congrArg ExponentialLists.encode (NumericalNamed.freeVariables_variable_parameter _ _ σ π d _)

theorem substituteTerm_coordinate (V : Carrier) (x t z : ℕ) :
    substituteTerm σ π d x t z =
      fromPolynomialWord d (substitutionResult V σ π d x (toPolynomialWord d t) (toPolynomialWord d z)) :=
  congrArg (fromPolynomialWord d) (NumericalNamed.substitutionResult_variable_parameter _ _ σ π d _ _ _)

theorem substituteFormula_coordinate (V : Carrier) (x t z : ℕ) :
    substituteFormula σ π d x t z =
      if PrintedSubstitutionTag.Parses variableCarrier σ π d false t ∧
          PrintedSubstitutionTag.Parses variableCarrier σ π d true z then
        writeOption d (substitutionResult V σ π d x (toPolynomialWord d t) (toPolynomialWord d z))
      else 0 :=
  congrArg (fun result : ℕ =>
    if PrintedSubstitutionTag.Parses variableCarrier σ π d false t ∧
        PrintedSubstitutionTag.Parses variableCarrier σ π d true z then writeOption d result else 0)
    (NumericalNamed.substitutionResult_variable_parameter variableCarrier V σ π d x
      (toPolynomialWord d t) (toPolynomialWord d z))

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
