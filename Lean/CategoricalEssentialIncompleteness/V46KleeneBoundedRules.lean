/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedRulesInferences
public import CategoricalEssentialIncompleteness.V46KleeneBoundedSubstitutionInstance

/-! # A bounded Df12 test on the original deduction number

The initial test reads a member of the given system. The unary and binary
tests use Df9 and Df10 on the equations in the premise numbers. The root
keeps its original exponents at two, three and five.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedRules
open KleeneEquational.Arithmetic

def systemTest : 𝚺₀.Semisentence 1 := systemFormula BoundedTerm.equationTest
def memberTest : 𝚺₀.Semisentence 2 := memberFormula BoundedTerm.equationTest

def unaryStepTest : 𝚺₀.Semisentence 2 :=
  unaryFormula BoundedTerm.equationTest BoundedSubstitution.occurrenceTest BoundedSubstitution.substitutionTest

def binaryStepTest : 𝚺₀.Semisentence 3 :=
  binaryFormula BoundedTerm.termTest BoundedTerm.equationTest BoundedSubstitution.occurrenceTest
    BoundedSubstitution.substitutionTest

def initialTest : 𝚺₀.Semisentence 2 :=
  let P := BoundedPrimePower.test
  .mkSigma “z w. ∃ c <⁺ w, !memberTest.val z c ∧ !P.val w c 2”

def unaryTest : 𝚺₀.Semisentence 2 :=
  let V := BoundedPrimePower.valuation
  let A := BoundedSymbols.nodeTest
  .mkSigma “w s. !V.val s 3 w ∧ ∃ c <⁺ w, !V.val c 2 w ∧ ∃ d <⁺ s, !V.val d 2 s ∧
    !A.val w c s ∧ !unaryStepTest.val c d”

def binaryTest : 𝚺₀.Semisentence 3 :=
  let V := BoundedPrimePower.valuation
  .mkSigma “w s t. !V.val s 3 w ∧ !V.val t 5 w ∧ ∃ c <⁺ w, !V.val c 2 w ∧
    ∃ d <⁺ s, !V.val d 2 s ∧ ∃ e <⁺ t, !V.val e 2 t ∧ !tripleTest.val w c s t ∧
    !binaryStepTest.val c d e”

def deductionTest : 𝚺₀.Semisentence 2 :=
  BoundedDeductionTable.test (BoundedDeductionTable.oneStep initialTest unaryTest binaryTest)

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem systemTest_eval (z : M) : systemTest.val.Evalb ![z] ↔ systemOK z :=
  system_eval _ BoundedTerm.equation_eval z

theorem memberTest_eval (z c : M) : memberTest.val.Evalb ![z,c] ↔ memberAt z c :=
  member_eval _ BoundedTerm.equation_eval z c

theorem unaryStep_eval (c d : M) : unaryStepTest.val.Evalb ![c,d] ↔ unaryStep c d :=
  unary_eval _ _ _ BoundedTerm.equation_eval BoundedSubstitution.occurrenceTest_eval
    BoundedSubstitution.substitutionTest_eval c d

theorem binaryStep_eval (c d e : M) : binaryStepTest.val.Evalb ![c,d,e] ↔ binaryStep c d e :=
  binary_eval _ _ _ _ BoundedTerm.term_eval BoundedTerm.equation_eval
    BoundedSubstitution.occurrenceTest_eval BoundedSubstitution.substitutionTest_eval c d e

theorem initial_eval (z w : M) : initialTest.val.Evalb ![z,w] ↔ isInitial z w := by
  have h (c : M) := BoundedPrimePower.test_eval (2:M) c w (by norm_num)
  have raw : initialTest.val.Evalb ![z,w] ↔ ∃ c≤w, memberAt z c ∧ w=power 2 c := by
    simp [initialTest,memberTest_eval,h]
  rw [raw,isInitial_iff]
  exact ⟨fun ⟨c,_,hm,he⟩ => ⟨c,hm,he⟩,fun ⟨c,hm,he⟩ =>
    ⟨c,(lt_power 2 c (by norm_num)).le.trans_eq he.symm,hm,he⟩⟩

theorem unaryTest_eval (w s : M) : unaryTest.val.Evalb ![w,s] ↔ s=coordinate 1 w ∧ unaryNode w s := by
  simp [unaryTest,BoundedTerm.val_three,BoundedTerm.val_two,coordinate_bound,BoundedSymbols.node_eval,
    unaryNode,unaryApplicationNumber,unaryStep_eval]

theorem binaryTest_eval (w s t : M) : binaryTest.val.Evalb ![w,s,t] ↔
    s=coordinate 1 w ∧ t=coordinate 2 w ∧ binaryNode w s t := by
  simp [binaryTest,BoundedTerm.val_three,BoundedTerm.val_five,BoundedTerm.val_two,coordinate_bound,
    triple_eval,binaryNode,unaryApplicationNumber,deductionNumber,mul_assoc,binaryStep_eval,
    numeral_eq_natCast_app]

theorem deduction_eval (z w : M) : deductionTest.val.Evalb ![w,z] ↔ derives z w :=
  BoundedDeductionTable.test_of_rules _ _ _ initial_eval unaryTest_eval binaryTest_eval z w

end Models

def deductionLaw (D : 𝚺₀.Semisentence 2) (P : 𝚫₁.Semisentence 2) : ArithmeticSentence :=
  “∀ z w, !D.val w z ↔ !P.sigma.val w z”

theorem deduction_PA : 𝗣𝗔 ⊢ deductionLaw deductionTest PrimeCoordinates.deductionTest := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,deductionLaw] using (deduction_eval (M := M))

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedRules
