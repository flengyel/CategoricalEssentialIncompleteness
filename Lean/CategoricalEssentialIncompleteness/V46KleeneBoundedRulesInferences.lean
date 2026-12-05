/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedRulesFields

/-! # Bounded formulas for Df9 and Df10

Df9 substitutes a numeral for an occurring variable. Df10 uses a
numerical equation and a closed equation, with a context strictly below
the latter equation. Every field in these tests is an exponent in the
given codes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedRules
open KleeneEquational.Arithmetic

def tripleTest : 𝚺₀.Semisentence 4 :=
  let P := BoundedPrimePower.test
  let D := BoundedSymbols.nodeTest
  .mkSigma “w c s t. ∃ h <⁺ w, ∃ v <⁺ w, !D.val h c s ∧ !P.val v t 5 ∧ w=h*v”

def numericalAppTest : 𝚺₀.Semisentence 1 :=
  let C := BoundedTerm.canonicalTest
  let V := BoundedPrimePower.valuation
  let F := BoundedSymbols.letterTest 29
  let A := allFields numeralCodeFormula
  .mkSigma “z. !C.val z ∧ 2∣z ∧ (∃ h <⁺ z, !V.val h 2 z ∧ !F.val h) ∧ !A.val 3 z”

def numericalEqTest (E : 𝚺₀.Semisentence 1) : 𝚺₀.Semisentence 1 :=
  let V := BoundedPrimePower.valuation
  .mkSigma “e. !E.val e ∧ (∃ l <⁺ e, !V.val l 3 e ∧ !numericalAppTest.val l) ∧
    ∃ r <⁺ e, !V.val r 5 e ∧ !numeralCodeFormula.val r”

def unaryFormula (E : 𝚺₀.Semisentence 1) (O : 𝚺₀.Semisentence 2)
    (S : 𝚺₀.Semisentence 4) : 𝚺₀.Semisentence 2 := .mkSigma
  “c d. !E.val d ∧ ∃ x<d, ∃ n<c, !O.val d x ∧ !numeralCodeFormula.val n ∧ !S.val c d n x”

def binaryFormula (T E : 𝚺₀.Semisentence 1) (O : 𝚺₀.Semisentence 2)
    (S : 𝚺₀.Semisentence 4) : 𝚺₀.Semisentence 3 :=
  let N := numericalEqTest E
  let V := BoundedPrimePower.valuation
  .mkSigma “c d e. !N.val e ∧ (!E.val d ∧ ∀ x<d, ¬!O.val d x) ∧
    ∃ p <⁺ d, !V.val p 3 d ∧ ∃ q <⁺ d, !V.val q 5 d ∧
    ∃ l <⁺ e, !V.val l 3 e ∧ ∃ r <⁺ e, !V.val r 5 e ∧ ∃ b <⁺ c, !V.val b 5 c ∧
    !tripleTest.val c 15 p b ∧
    ∃ u<d, !T.val u ∧ !O.val u 25 ∧ !S.val q u l 25 ∧ !S.val b u r 25”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem triple_eval (w c s t : M) :
    tripleTest.val.Evalb ![w,c,s,t] ↔ w=unaryApplicationNumber c s*power 5 t := by
  let h := unaryApplicationNumber c s
  let v := power (5:M) t
  have hv : 0<v := power_pos 5 t (by norm_num)
  have hh : 0<h := unaryApplicationNumber_pos c s
  have h5 (d : M) := BoundedPrimePower.test_eval (5:M) t d (by norm_num)
  have raw : tripleTest.val.Evalb ![w,c,s,t] ↔ h≤w ∧ v≤w ∧ w=h*v := by
    simp [tripleTest,h5,BoundedSymbols.node_eval,h,v,numeral_eq_natCast_app]
  rw [raw]
  refine ⟨fun h => h.2.2, ?_⟩
  rintro rfl
  exact ⟨le_mul_of_one_le_right hh.le (FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp hv),
    le_mul_of_one_le_left hv.le (FFL.FirstOrder.Arithmetic.pos_iff_one_le.mp hh),rfl⟩

private theorem after_head (i : M) : 3≤primeAt i ↔ i≠0 := by
  rw [←primeAt_one,primeAt_strictMono.le_iff_le,←FFL.FirstOrder.Arithmetic.pos_iff_one_le]
  exact pos_iff_ne_zero

theorem numericalApp_eval (z : M) : numericalAppTest.val.Evalb ![z] ↔ numericalApp z := by
  by_cases hc : primeProduct z (length z)=z
  · have h (i : M) := after_head i
    simp [numericalAppTest,numericalApp,BoundedTerm.canonical_eval,hc,BoundedTerm.two_divides hc,
      allFields_eval numeralCodeFormula 3 z hc,h,numeralCode_eval,BoundedTerm.val_two,
      BoundedSymbols.letter_eval 29 (by decide),coordinate_bound]
  · simp [numericalAppTest,numericalApp,BoundedTerm.canonical_eval,hc,Ne.symm hc]

theorem numericalEq_eval (E : 𝚺₀.Semisentence 1) (hE : ∀ c : M, E.val.Evalb ![c] ↔ equationOK c)
    (e : M) : (numericalEqTest E).val.Evalb ![e] ↔ numericalEq e := by
  simp [numericalEqTest,numericalEq,hE,numericalApp_eval,numeralCode_eval,BoundedTerm.val_three,
    BoundedTerm.val_five,coordinate_bound,numeral_eq_natCast_app]

theorem unary_eval (E : 𝚺₀.Semisentence 1) (O : 𝚺₀.Semisentence 2) (S : 𝚺₀.Semisentence 4)
    (hE : ∀ c : M, E.val.Evalb ![c] ↔ equationOK c) (hO : ∀ e x : M, O.val.Evalb ![e,x] ↔ occurs e x)
    (hS : ∀ d e t x : M, S.val.Evalb ![d,e,t,x] ↔ substitutes d e t x) (c d : M) :
    (unaryFormula E O S).val.Evalb ![c,d] ↔ unaryStep c d := by
  simp [unaryFormula,unaryStep,hE,hO,hS,numeralCode_eval]

theorem binary_eval (T E : 𝚺₀.Semisentence 1) (O : 𝚺₀.Semisentence 2) (S : 𝚺₀.Semisentence 4)
    (hT : ∀ u : M, T.val.Evalb ![u] ↔ term u) (hE : ∀ c : M, E.val.Evalb ![c] ↔ equationOK c)
    (hO : ∀ e x : M, O.val.Evalb ![e,x] ↔ occurs e x)
    (hS : ∀ d e t x : M, S.val.Evalb ![d,e,t,x] ↔ substitutes d e t x) (c d e : M) :
    (binaryFormula T E O S).val.Evalb ![c,d,e] ↔ binaryStep c d e := by
  simp [binaryFormula,binaryStep,closedEq,hasContext,numericalEq_eval E hE,hT,hE,hO,hS,
    BoundedTerm.val_three,BoundedTerm.val_five,coordinate_bound,triple_eval,
    equationNumber,unaryApplicationNumber,numeral_eq_natCast_app]

end Models
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedRules
