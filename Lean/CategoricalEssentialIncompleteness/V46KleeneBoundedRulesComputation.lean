/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedRules

/-! # Bounded Df13 and its original least successful stage

The head of the last equation in the system supplies the function
letter. Its application to the given input numeral is the entire left
side of the equation concluded by the deduction. The right side is a
numeral. Bounded minimization ranges over the original deduction numbers.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedRules
open KleeneEquational.Arithmetic

def principalTest : 𝚺₀.Semisentence 2 :=
  let V := BoundedPrimePower.valuation
  .mkSigma “p z. ∃ c <⁺ z, !lastField.val c z ∧ ∃ l <⁺ c, !V.val l 3 c ∧ !V.val p 2 l”

def headTest : 𝚺₀.Semisentence 3 :=
  let V := BoundedPrimePower.valuation
  let N := BoundedSymbols.numeralTest
  let F := BoundedSymbols.letterTest 29
  let A := BoundedSymbols.nodeTest
  .mkSigma “p x w. !F.val p ∧ ∃ c <⁺ w, !V.val c 2 w ∧ ∃ l <⁺ c, !V.val l 3 c ∧
    ∃ r <⁺ c, !V.val r 5 c ∧ ∃ a <⁺ l, !V.val a 3 l ∧ !N.val a x ∧
    !A.val l p a ∧ !tripleTest.val c 15 l r ∧ !numeralCodeFormula.val r”

def acceptedTest : 𝚺₀.Semisentence 3 := .mkSigma
  “z x w. !deductionTest.val w z ∧ ∃ p <⁺ z, !principalTest.val p z ∧ !headTest.val p x w”

def firstTest : 𝚺₀.Semisentence 3 :=
  .mkSigma “z x w. !acceptedTest.val z x w ∧ ∀ u<w, ¬!acceptedTest.val z x u”

def outputNumeral : 𝚺₀.Semisentence 2 :=
  let V := BoundedPrimePower.valuation
  let N := BoundedSymbols.numeralTest
  .mkSigma “w y. ∃ c <⁺ w, !V.val c 2 w ∧ ∃ r <⁺ c, !V.val r 5 c ∧ !N.val r y”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem principal_bound (z : M) : principalFunction z≤z :=
  (coordinate_bound 0 _).trans ((coordinate_bound 1 _).trans (coordinate_bound (length z-1) z))

theorem principal_eval (z p : M) (hz : systemOK z) : principalTest.val.Evalb ![p,z] ↔ p=principalFunction z := by
  have he : finalEquation z≤z := coordinate_bound _ _
  simp [principalTest,principalFunction,lastField_eval z _ hz.1 hz.2.1,BoundedTerm.val_three,
    BoundedTerm.val_two,he,coordinate_bound]

def withHead (p x w : M) : Prop :=
  letter 29 p ∧ coordinate 0 w=Rules.expectedEquation p x (coordinate 2 (coordinate 0 w)) ∧
    numeralCode (coordinate 2 (coordinate 0 w))

private theorem head_fields (p x w : M) :
    withHead p x w ↔
      let c := coordinate 0 w
      let l := coordinate 1 c
      let r := coordinate 2 c
      let a := coordinate 1 l
      letter 29 p ∧ a=numeralValue x ∧ l=unaryApplicationNumber p a ∧ c=equationNumber l r ∧ numeralCode r := by
  let c := coordinate 0 w
  let l := coordinate 1 c
  let r := coordinate 2 c
  let a := coordinate 1 l
  change (letter 29 p ∧ c=equationNumber (unaryApplicationNumber p (numeralValue x)) r ∧ numeralCode r) ↔ _
  dsimp only
  constructor
  · rintro ⟨hf,he,hr⟩
    have hl : l=unaryApplicationNumber p (numeralValue x) :=
      (congrArg (coordinate 1) he).trans (equation_left _ _)
    have ha : a=numeralValue x := (congrArg (coordinate 1) hl).trans (application_argument _ _)
    exact ⟨hf,ha,hl.trans (congrArg (unaryApplicationNumber p) ha.symm),
      he.trans (congrArg (fun u => equationNumber u r) hl.symm),hr⟩
  · rintro ⟨hf,ha,hl,he,hr⟩
    exact ⟨hf,he.trans (congrArg (fun u => equationNumber u r)
      (hl.trans (congrArg (unaryApplicationNumber p) ha))),hr⟩

theorem head_eval (p x w : M) : headTest.val.Evalb ![p,x,w] ↔ withHead p x w := by
  rw [head_fields]
  simp [headTest,BoundedSymbols.letter_eval 29 (by decide),BoundedTerm.val_two,BoundedTerm.val_three,
    BoundedTerm.val_five,BoundedSymbols.node_eval,BoundedSymbols.numeral_eval,triple_eval,numeralCode_eval,
    coordinate_bound,equationNumber,unaryApplicationNumber,numeral_eq_natCast_app]

theorem head_bounds {p x w : M} (hh : withHead p x w) : p≤w ∧ x≤w := by
  obtain ⟨_,ha,hl,_,_⟩ := (head_fields p x w).mp hh
  let l := coordinate 1 (coordinate 0 w)
  have lw : l≤w := (coordinate_bound 1 _).trans (coordinate_bound 0 _)
  have hp : coordinate 0 l=p := (congrArg (coordinate 0) hl).trans (application_head _ _)
  exact ⟨hp ▸ (coordinate_bound 0 l).trans lw,
    (numeral_lower x).trans (ha.symm.le.trans ((coordinate_bound 1 l).trans lw))⟩

theorem accepted_eval (z x w : M) : acceptedTest.val.Evalb ![z,x,w] ↔ accepted z x w := by
  by_cases hd : derives z w
  · have hs := derives_system hd
    simp [acceptedTest,accepted,deduction_eval,hd,principal_eval z _ hs,head_eval,withHead,principalConclusion,
      principal_bound]
  · simp [acceptedTest,accepted,deduction_eval,hd]

theorem first_eval (z x w : M) : firstTest.val.Evalb ![z,x,w] ↔ firstAccepted z x w := by
  simp [firstTest,firstAccepted,accepted_eval]

theorem outputNumeral_eval (w y : M) : outputNumeral.val.Evalb ![w,y] ↔
    coordinate 2 (coordinate 0 w)=numeralValue y := by
  simp [outputNumeral,BoundedTerm.val_two,BoundedTerm.val_five,BoundedSymbols.numeral_eval,
    coordinate_bound,numeral_eq_natCast_app]
  exact ⟨fun h => h.2.symm,fun h => ⟨h ▸ coordinate_bound 2 (coordinate 0 w),h.symm⟩⟩

theorem output_at {z x w : M} (hw : firstAccepted z x w) (y : M) :
    outputNumeral.val.Evalb ![w,y] ↔ rawOutputGraph.val.Evalb ![w,y] :=
  (outputNumeral_eval w y).trans (principalConclusion_output hw.1.2 y).symm

end Models

def firstLaw (K : 𝚺₀.Semisentence 3) (F : 𝚫₁.Semisentence 3) : ArithmeticSentence :=
  “∀ z x w, !K.val z x w ↔ !F.sigma.val z x w”

theorem first_PA : 𝗣𝗔 ⊢ firstLaw firstTest PrimeCoordinates.firstAcceptedTest := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,firstLaw] using (first_eval (M := M))

theorem first_nat (z x w : ℕ) : firstTest.val.Evalb ![z,x,w] ↔ leastDeduction z x w :=
  (first_eval z x w).trans (firstAccepted_nat z x w)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedRules
