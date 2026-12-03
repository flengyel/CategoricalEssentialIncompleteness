/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedSubstitution
public import CategoricalEssentialIncompleteness.V46KleeneBoundedTerms

/-! # Bounded formulas for substitution and occurrence in Kleene's equational language (Df7 and Df8) -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSubstitution

def substitutionTest : 𝚺₀.Semisentence 4 :=
  df7 (BoundedSymbols.letterTest 25) BoundedTerm.termTest BoundedTerm.equationTest

def occurrenceTest : 𝚺₀.Semisentence 2 :=
  df8 (BoundedSymbols.letterTest 25) BoundedTerm.termTest BoundedTerm.equationTest

def instanceSentence (S : 𝚺₀.Semisentence 4) (O : 𝚺₀.Semisentence 2)
    (D : 𝚫₁.Semisentence 4) (E : 𝚫₁.Semisentence 2) : ArithmeticSentence :=
  “(∀ d e t x, !S.val d e t x ↔ !D.sigma.val d e t x) ∧ (∀ e x, !O.val e x ↔ !E.sigma.val e x)”

def instanceLaws : ArithmeticSentence :=
  instanceSentence substitutionTest occurrenceTest PrimeCoordinates.substitutionTest PrimeCoordinates.occurrenceTest

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem substitutionTest_eval (d e t x : M) : substitutionTest.val.Evalb ![d,e,t,x] ↔ substitutes d e t x :=
  df7_eval (BoundedSymbols.letter_eval 25 (by decide)) BoundedTerm.term_eval BoundedTerm.equation_eval d e t x

theorem occurrenceTest_eval (e x : M) : occurrenceTest.val.Evalb ![e,x] ↔ occurs e x :=
  df8_eval (BoundedSymbols.letter_eval 25 (by decide)) BoundedTerm.term_eval BoundedTerm.equation_eval e x

end Models

theorem substitution_PA : 𝗣𝗔 ⊢ instanceLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,instanceLaws,instanceSentence] using
    And.intro (substitutionTest_eval (M := M)) (occurrenceTest_eval (M := M))

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSubstitution
