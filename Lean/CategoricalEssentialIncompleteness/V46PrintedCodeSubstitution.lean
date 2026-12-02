/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PrintedSyntaxAlgebra
public import CategoricalEssentialIncompleteness.V46NamedCodeSubstitution
public import CategoricalEssentialIncompleteness.V46PrintedSubstitutionTag

/-! # Substitution on the printed words of Sections 6 and 7 -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
open SyntacticPredicates SyntacticLists SyntacticSyntax NamedPostfixEncoding ConcreteNamedSubstitution

variable (σ π : ℕ → Carrier) (d : ℕ)
local notation "wordsOf" => printedCarrier d variableCarrier σ π
local notation "plainOf" => fun s => Postfix.plainCarrier s (termPolynomial σ d) (formulaPolynomial π d)

/-- Read a printed word as the corresponding accepted input of the substitution program. -/
def readWord (s : Bool) (z : Obj 𝗣𝗔 ℕ (wordsOf s)) : Obj 𝗣𝗔 ℕ (plainOf s) :=
  ⟨toPolynomialWord d z.val, (Postfix.carrier_plain_model s _ _ _).mp
    ((printedCarrier_eval d variableCarrier σ π s z.val).mp z.property).2⟩

theorem readWord_inverse (s : Bool) (z : Obj 𝗣𝗔 ℕ (wordsOf s)) :
    fromPolynomialWord d (readWord σ π d s z).val = z.val :=
  from_to variableCarrier σ π d z.val ((printedCarrier_eval d variableCarrier σ π s z.val).mp z.property).1

def variableWord (x : ℕ) : ℕ := ExponentialLists.cons ((Constructor.variableName (d := d)).record x) 0

theorem read_variable (x : ℕ) : toPolynomialWord d (variableWord d x) =
    termCode (.var x : NamedFiniteSyntax.Term (Symbols σ) d) := by
  have h := to_snoc d (0 : ℕ) (.variableName : Constructor d) x
  have k := constructor_word σ variableCarrier σ (.variableName : Constructor d) x (fun _ => 0)
  have hz : toPolynomialWord d (0 : ℕ) = 0 := by simp [toPolynomialWord]
  rw [hz] at h
  change _ = SyntacticSyntax.Coding.constructor false (termPolynomial σ d) ⟪x,0⟫
  simpa [variableWord,toPolynomialWord,Constructor.arity,Constructor.hasFormulaSort,rootInput,argumentWords,
    termPolynomial,termShape] using h.trans k.symm

theorem variableWord_member (x : ℕ) : (wordsOf false).val.Evalb ![variableWord d x] := by
  apply (printedCarrier_eval d variableCarrier σ π false _).mpr
  constructor
  · apply (printedCoefficients_iff variableCarrier σ π d _).mpr
    intro i hi
    have hi' : i < 1 := by simpa [variableWord] using hi
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi'
    subst i
    exact ⟨.variableName, x, by simp [variableWord], by simp [Allowed, variableCarrier]⟩
  · rw [read_variable σ d]
    exact termCode_member π (.var x)

/-- Transport the entire option, including failure, after substituting into a formula. -/
def writeOption (v : ℕ) : ℕ :=
  if π₂ v = 1 then ok (fromPolynomialWord d (π₁ v)) else v

@[simp] theorem writeOption_ok (w : ℕ) : writeOption d (ok w) = ok (fromPolynomialWord d w) := by
  simp [writeOption,ok]

@[simp] theorem writeOption_failure : writeOption d 0 = 0 := by simp [writeOption,pi₂_zero]

def substituteTerm (x t z : ℕ) : ℕ := fromPolynomialWord d
  (substitutionResult variableCarrier σ π d x (toPolynomialWord d t) (toPolynomialWord d z))

/-- The success tag of Proposition 6.7 on arbitrary printed input words. -/
abbrev formulaSubstitutionTag (x t z : ℕ) : ℕ :=
  PrintedSubstitutionTag.tag variableCarrier σ π d x t z

/-- Substitute into a printed formula. A replacement or formula of the wrong shape gives failure. -/
def substituteFormula (x t z : ℕ) : ℕ :=
  if PrintedSubstitutionTag.Parses variableCarrier σ π d false t ∧
      PrintedSubstitutionTag.Parses variableCarrier σ π d true z then
    writeOption d (substitutionResult variableCarrier σ π d x (toPolynomialWord d t) (toPolynomialWord d z))
  else 0

theorem substituteFormula_on_words (x t z : ℕ) (ht : (wordsOf false).val.Evalb ![t])
    (hz : (wordsOf true).val.Evalb ![z]) :
    substituteFormula σ π d x t z =
      writeOption d (substitutionResult variableCarrier σ π d x (toPolynomialWord d t) (toPolynomialWord d z)) := by
  exact ite_eq_left ⟨PrintedSubstitutionTag.parses_of_member variableCarrier σ π d false t ht,
    PrintedSubstitutionTag.parses_of_member variableCarrier σ π d true z hz⟩

theorem substituteFormula_of_malformed (x t z : ℕ)
    (h : ¬ PrintedSubstitutionTag.Parses variableCarrier σ π d false t ∨
         ¬ PrintedSubstitutionTag.Parses variableCarrier σ π d true z) :
    substituteFormula σ π d x t z = 0 := by
  rcases h with h | h <;> simp [substituteFormula, h]

theorem formulaSubstitutionTag_of_malformed (x t z : ℕ)
    (h : ¬ PrintedSubstitutionTag.Parses variableCarrier σ π d false t ∨
         ¬ PrintedSubstitutionTag.Parses variableCarrier σ π d true z) :
    formulaSubstitutionTag σ π d x t z = 0 :=
  PrintedSubstitutionTag.tag_on_ill_formed_input variableCarrier σ π d x t z h

theorem substituteFormula_empty_replacement (x z : ℕ) :
    substituteFormula σ π d x 0 z = 0 ∧ formulaSubstitutionTag σ π d x 0 z = 0 := by
  have h := PrintedSubstitutionTag.empty_is_malformed (M := ℕ) variableCarrier σ π d false
  exact ⟨substituteFormula_of_malformed σ π d x 0 z (Or.inl h),
    formulaSubstitutionTag_of_malformed σ π d x 0 z (Or.inl h)⟩

theorem formulaSubstitutionTag_one_iff (x t z : ℕ) (ht : (wordsOf false).val.Evalb ![t])
    (hz : (wordsOf true).val.Evalb ![z]) :
    formulaSubstitutionTag σ π d x t z = 1 ↔ π₂ (substituteFormula σ π d x t z) = 1 := by
  rw [substituteFormula_on_words σ π d x t z ht hz]
  let q := substitutionResult variableCarrier σ π d x (toPolynomialWord d t) (toPolynomialWord d z)
  have hw : π₂ (writeOption d q) = π₂ q := by
    by_cases h : π₂ q = 1 <;> simp [writeOption, ok, h]
  change formulaSubstitutionTag σ π d x t z = 1 ↔ π₂ (writeOption d q) = 1
  rw [hw]
  exact PrintedSubstitutionTag.tag_one_iff_success_on_carriers variableCarrier σ π d x t z ht hz

def occurrences (z : ℕ) : ℕ :=
  ExponentialLists.encode (freeVariables variableCarrier σ π d (toPolynomialWord d z))

theorem term_identity (x : ℕ) (z : Obj 𝗣𝗔 ℕ (wordsOf false)) :
    substituteTerm σ π d x (variableWord d x) z.val = z.val := by
  unfold substituteTerm
  rw [read_variable σ d]
  exact (congrArg (fromPolynomialWord d) (NamedPlainSemantics.term_code_identity σ π d x
    (readWord σ π d false z))).trans (readWord_inverse σ π d false z)

theorem formula_identity (x : ℕ) (z : Obj 𝗣𝗔 ℕ (wordsOf true)) :
    substituteFormula σ π d x (variableWord d x) z.val = ok z.val := by
  rw [substituteFormula_on_words σ π d x _ _ (variableWord_member σ π d x) z.property,
    read_variable σ d]
  have h := NamedPlainSemantics.formula_code_identity σ π d x (readWord σ π d true z)
  change substitutionResult _ _ _ _ _ _ (toPolynomialWord d z.val) = _ at h
  rw [h,writeOption_ok,readWord_inverse]

theorem term_absent (x : ℕ) (t z : Obj 𝗣𝗔 ℕ (wordsOf false))
    (h : member x (ExponentialLists.decode (occurrences σ π d z.val)) = 0) :
    substituteTerm σ π d x t.val z.val = z.val := by
  have hn := NamedPlainSemantics.term_code_absent σ π d x (readWord σ π d false t)
    (readWord σ π d false z) (by simpa [occurrences,readWord] using h)
  exact (congrArg (fromPolynomialWord d) hn).trans (readWord_inverse σ π d false z)

theorem formula_absent (x : ℕ) (t : Obj 𝗣𝗔 ℕ (wordsOf false)) (z : Obj 𝗣𝗔 ℕ (wordsOf true))
    (h : member x (ExponentialLists.decode (occurrences σ π d z.val)) = 0) :
    substituteFormula σ π d x t.val z.val = ok z.val := by
  rw [substituteFormula_on_words σ π d x t.val z.val t.property z.property]
  have hn := NamedPlainSemantics.formula_code_absent σ π d x (readWord σ π d false t)
    (readWord σ π d true z) (by simpa [occurrences,readWord] using h)
  exact (congrArg (writeOption d) hn).trans ((writeOption_ok d _).trans
    (congrArg ok (readWord_inverse σ π d true z)))

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
