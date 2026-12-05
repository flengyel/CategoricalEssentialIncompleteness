/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneRawReadoutPA

/-! # The numerical and PA statements for Kleene's equational computation -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational

example : numeral 0 = 23 := rfl
example (n : ℕ) : numeral (n + 1) = 2 ^ 21 * 3 ^ numeral n :=
  fixedPair_value 21 (numeral n)

example (i : ℕ) (xs : List ℕ) : component i (tuple xs) = xs[i]?.getD 0 := component_literal i xs
example : PrimrecPred isTerm := isTerm_primrec
example : PrimrecRel systemMember := systemMember_primrec
example : PrimrecRel unaryInference := unaryInference_primrec
example : PrimrecPred (fun p : ℕ × ℕ × ℕ => binaryInference p.1 p.2.1 p.2.2) := binaryInference_primrec
example : PrimrecPred (fun p : ℕ × ℕ × ℕ => leastDeduction p.1 p.2.1 p.2.2) := leastDeduction_primrec
example (x y : ℕ) : leastDeduction (singletonFact x y) x (singletonFact x y) := fact_leastDeduction x y
example (z : ℕ) : ¬deduction z 32 := thirtyTwo_not_deduction z
example : rawOutput 32=1 := rawOutput_thirtyTwo
example (z x y : ℕ) : Arithmetization.graph.val.Evalb ![z,x,y] ↔
    ∃ q : ℕ, leastDeduction z x q ∧ rawOutput q=y := Arithmetization.graph_nat z x y
example (x y : ℕ) : 𝗣𝗔 ⊢ (Arithmetization.factSentence x y).val := Arithmetization.fact_numerals_PA x y

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example : Arithmetic.numeralValue (0 : M) = 23 := Arithmetic.numeral_zero
example (n : M) : Arithmetic.numeralValue (n + 1) =
    Arithmetic.power 2 21 * Arithmetic.power 3 (Arithmetic.numeralValue n) :=
  Arithmetic.numeral_succ n

example (z w : M) : Rules.derives z w ↔ Rules.isLeaf z w ∨
    (Rules.isUnary w ∧ Rules.derives z (Rules.left w)) ∨
    (Rules.isBinary w ∧ Rules.derives z (Rules.left w) ∧ Rules.derives z (Rules.right w)) :=
  Rules.derives_iff z w

example (z x w : M) : Arithmetization.least.val.Evalb ![z,x,w] ↔
    Arithmetization.successful.val.Evalb ![z,x,w] ∧ ∀ s<w, ¬Arithmetization.successful.val.Evalb ![z,x,s] :=
  Arithmetization.least_eval z x w

example (l n s t y : M) : Arithmetic.rawOutputGraph.val.Evalb
    ![Arithmetic.deductionNumber (Arithmetic.equationNumber l (Arithmetic.numeralValue n)) s t,y] ↔ y=n :=
  Arithmetic.read_conclusion l n s t y

example (e x q y : M) (hs : Arithmetization.successful.val.Evalb ![e,x,q]) :
    Arithmetic.rawOutputGraph.val.Evalb ![q,y] ↔ Rules.right (Rules.root q)=Arithmetic.numeralValue y :=
  Arithmetization.successful_output hs y

example (e x y : M) : UniformTrace.graph.val.Evalb ![Arithmetization.compile e,x,y] ↔
    Arithmetization.graph.val.Evalb ![e,x,y] := Arithmetization.compile_eval e x y

end Models

example : Primrec (Arithmetization.compile : ℕ → ℕ) := Arithmetization.compile_primrec
example : 𝗣𝗔 ⊢ Arithmetization.compilerSentence := Arithmetization.compiler_PA
example : 𝗣𝗔 ⊢ Arithmetization.invalidReadout := Arithmetization.invalidReadout_PA

#print axioms component_literal
#print axioms component_primrec
#print axioms isTerm_primrec
#print axioms systemMember_primrec
#print axioms substitute_compound
#print axioms unaryInference_primrec
#print axioms binaryInference_primrec
#print axioms deduction_iff
#print axioms leastDeduction_primrec
#print axioms fact_evaluation
#print axioms rawOutput_thirtyTwo
#print axioms thirtyTwo_not_deduction
#print axioms Arithmetic.numeral_PA
#print axioms Arithmetic.readout_PA
#print axioms Arithmetic.conclusions_PA
#print axioms Rules.derives_iff
#print axioms Rules.derives_nat
#print axioms Rules.concludes_nat
#print axioms Arithmetization.successful_output
#print axioms Arithmetization.graph_nat
#print axioms Arithmetization.fact_numerals_PA
#print axioms Arithmetization.compile_primrec
#print axioms Arithmetization.compiler_PA
#print axioms Arithmetization.invalidReadout_PA

end CategoricalEssentialIncompleteness.V46.KleeneEquational
