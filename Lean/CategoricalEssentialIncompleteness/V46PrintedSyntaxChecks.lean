/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PrintedCodeSubstitution

/-! # The constructor words of Sections 6 and 7 at the printed types -/
@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
open SyntacticPredicates SyntacticSyntax
variable (d : ℕ)

theorem variable_zero_codes :
    variableWord d 0 = 8 ∧ toPolynomialWord d (8 : ℕ) = 1 ∧ fromPolynomialWord d (1 : ℕ) = 8 := by
  let c := Constructor.variableName (d := d)
  have hp : ExponentialLists.cons (c.record (0 : ℕ)) 0 = 8 := by
    norm_num [c,Constructor.record,Constructor.tag,Constructor.labelled,
      ExponentialLists.cons,ExponentialPairing.code_nat]
  have hn : concat (0 : ℕ) (c.polynomialRecord 0) = 1 := by
    norm_num [c,Constructor.polynomialRecord,adjoin,Arithmetic.pair]
  have ht := to_snoc d (0 : ℕ) c 0
  have hf := from_snoc d (0 : ℕ) c 0
  have ht0 : toPolynomialWord d (0 : ℕ) = 0 := by simp [toPolynomialWord]
  have hf0 : fromPolynomialWord d (0 : ℕ) = 0 := by simp [fromPolynomialWord]
  rw [ExponentialLists.append_nil,hp,ht0,hn] at ht
  rw [hn,hf0,ExponentialLists.append_nil,hp] at hf
  exact ⟨hp,ht,hf⟩

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (V : Carrier) (σ π : ℕ → Carrier)

example (c e : Constructor d) (l m : M) :
    c.record l = e.record m ↔ c = e ∧ (c.labelled = true → l = m) :=
  Constructor.record_eq_iff c e l m

example (s : Bool) (z : M) : (printedCarrier d V σ π s).val.Evalb ![z] ↔
    (printedCoefficients V σ π d).val.Evalb ![z] ∧
      (nativeCarrier d V σ π s).val.Evalb ![toPolynomialWord d z] :=
  printedCarrier_eval d V σ π s z

example (z : M) (hz : (printedCoefficients V σ π d).val.Evalb ![z]) :
    fromPolynomialWord d (toPolynomialWord d z) = z := from_to V σ π d z hz

example (w : M) (hw : (nativeCoefficients V σ π d).val.Evalb ![w]) :
    toPolynomialWord d (fromPolynomialWord d w) = w := to_from V σ π d w hw

example (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] (P : PredicateCategory T) :
    IsInitial (SyntaxPolynomial.algebraWithParameters
      (SyntaxPolynomial.termExpression (D := PredicateCategory T) V σ d)
      (SyntaxPolynomial.formulaExpression (D := PredicateCategory T) V π d) (algebra T V σ π d) P) :=
  initialOver T V σ π d P

example (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] : CategoricalSyntax (D := PredicateCategory T) V σ π d :=
  syntaxOfWords T V σ π d

#print axioms Constructor.tag_injective
#print axioms Constructor.record_eq_iff
#print axioms from_to
#print axioms to_from
#print axioms toWord_primrec
#print axioms fromWord_primrec
#print axioms printed_constructor
#print axioms wordIso
#print axioms initialOver
#print axioms syntaxOfWords
#print axioms term_identity
#print axioms formula_identity
#print axioms term_absent
#print axioms formula_absent
#print axioms variable_zero_codes

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
