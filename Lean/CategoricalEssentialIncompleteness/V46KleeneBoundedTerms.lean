/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedTermTable
public import CategoricalEssentialIncompleteness.V46KleeneBoundedSymbols

/-! # Bounded tests for Kleene's term and equation numbers

An equation has three fields. Its head is the symbol with Gödel number 15,
and the exponents of 3 and 5 are its left and right terms.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedTerm
open KleeneEquational.Arithmetic

def termTest : 𝚺₀.Semisentence 1 := grammar (BoundedSymbols.letterTest 25) (BoundedSymbols.letterTest 29)

def equationFormula (T : 𝚺₀.Semisentence 1) : 𝚺₀.Semisentence 1 :=
  let P := BoundedPrimePower.valuation
  .mkSigma “z. !canonicalTest.val z ∧ !finalPrimeTest.val 5 z ∧ !P.val 15 2 z ∧
    (∃ l<z, !P.val l 3 z ∧ !T.val l) ∧ ∃ r<z, !P.val r 5 z ∧ !T.val r”

def equationTest : 𝚺₀.Semisentence 1 := equationFormula termTest

def grammarSentence (D A B : 𝚺₀.Semisentence 1) (P : 𝚺₁.Semisentence 3) (L : 𝚺₁.Semisentence 2)
    (T E : 𝚫₁.Semisentence 1) : ArithmeticSentence :=
  “(∀ z, !D.val z ↔ ∃ k, !L.val k z ∧ !P.val z k z) ∧
    (∀ z, !A.val z ↔ !T.sigma.val z) ∧ (∀ z, !B.val z ↔ !E.sigma.val z)”

def grammarLaws : ArithmeticSentence :=
  grammarSentence canonicalTest termTest equationTest prefixGraph lengthGraph termGraph PrimeCoordinates.equationTest

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance boundedTermsSigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem term_eval (z : M) : termTest.val.Evalb ![z] ↔ term z :=
  grammar_eval (BoundedSymbols.letter_eval 25 (by decide)) (BoundedSymbols.letter_eval 29 (by decide)) z

theorem equation_shape (z : M) : equationOK z ↔
    primeProduct z (length z)=z ∧ length z=3 ∧ coordinate 0 z=15 ∧ term (coordinate 1 z) ∧ term (coordinate 2 z) := by
  constructor
  · intro h
    have head := (congrArg (coordinate 0) h.1.symm).trans (equation_head _ _)
    have len := (congrArg length h.1.symm).trans (equation_length (term_pos h.2.1) (term_pos h.2.2))
    have can : primeProduct z (length z)=z := by rw [len,primeProduct_three head,h.1]
    exact ⟨can,len,head,h.2.1,h.2.2⟩
  · rintro ⟨can,len,head,hl,hr⟩
    exact ⟨(primeProduct_three head).symm.trans ((congrArg (primeProduct z) len.symm).trans can),hl,hr⟩

theorem equation_eval (z : M) : equationTest.val.Evalb ![z] ↔ equationOK z := by
  rw [equation_shape]
  by_cases hc : primeProduct z (length z)=z
  · have hz := (prefix_pos z _).trans_eq hc
    have hs : (2:M)+1=3 := by norm_num
    have last : finalPrimeTest.val.Evalb ![5,z] ↔ length z=3 := by
      simpa only [primeAt_two,hs,eq_comm] using finalPrime_at hc (2:M)
    simp [equationTest,equationFormula,canonical_eval,hc,last,val_two,val_three,val_five,term_eval,
      coordinate_lt hz,numeral_eq_natCast_app,eq_comm]
  · simp [equationTest,equationFormula,canonical_eval,hc]

end Models

theorem grammar_PA : 𝗣𝗔 ⊢ grammarLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h1 (z : M) := canonical_eval z
  have h2 (z : M) := term_eval z
  have h3 (z : M) := equation_eval z
  simpa [models_iff,grammarLaws,grammarSentence,eq_comm] using And.intro h1 (And.intro h2 h3)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedTerm
