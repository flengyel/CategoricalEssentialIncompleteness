/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneCompoundSubstitutionPA

/-! # The PA sentence for Df7, clause 4

The input is a nonempty tuple representing a term or equation, with head
different from the subscript symbol. The result has the same length and
head. The bounded clause applies the typed substitution predicate to its
operands at every remaining index.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates

def compoundInputFormula (T E : 𝚫₁.Semisentence 1) (L : 𝚺₁.Semisentence 2) (P A : 𝚺₁.Semisentence 3) :
    𝚫₁.Semisentence 1 := .mkDelta
  (.mkSigma “e. (!T.sigma.val e ∨ !E.sigma.val e) ∧ ∃ l p h,
    !L.val l e ∧ !P.val p l e ∧ !A.val h 0 e ∧ 0<l ∧ p=e ∧ h≠27”)
  (.mkPi “e. (!T.pi.val e ∨ !E.pi.val e) ∧ ∀ l p h,
    !L.val l e → !P.val p l e → !A.val h 0 e → 0<l ∧ p=e ∧ h≠27”)

def compoundInputTest : 𝚫₁.Semisentence 1 := compoundInputFormula termGraph equationTest lengthGraph prefixGraph componentGraph

def resultFieldsFormula (L : 𝚺₁.Semisentence 2) (A : 𝚺₁.Semisentence 3) (S : 𝚫₁.Semisentence 4) :
    𝚫₁.Semisentence 4 := .mkDelta
  (.mkSigma “d e t x. ∃ k l h g, !L.val k d ∧ !L.val l e ∧ !A.val h 0 d ∧ !A.val g 0 e ∧
    k=l ∧ h=g ∧ ∀ i<l, i≠0 → ∃ a b, !A.val a i d ∧ !A.val b i e ∧ !S.sigma.val a b t x”)
  (.mkPi “d e t x. ∀ k l h g, !L.val k d → !L.val l e → !A.val h 0 d → !A.val g 0 e →
    k=l ∧ h=g ∧ ∀ i<l, i≠0 → ∀ a b, !A.val a i d → !A.val b i e → !S.pi.val a b t x”)

def resultFieldsTest : 𝚫₁.Semisentence 4 := resultFieldsFormula lengthGraph componentGraph substitutionTest

def clauseFourSentence (T V I : 𝚫₁.Semisentence 1) (S F : 𝚫₁.Semisentence 4) : ArithmeticSentence :=
  “(∀ e, !I.sigma.val e ↔ !I.pi.val e) ∧
    (∀ d e t x, !F.sigma.val d e t x ↔ !F.pi.val d e t x) ∧
    ∀ d e t x, !T.sigma.val t → !V.sigma.val x → !I.sigma.val e →
      (!S.sigma.val d e t x ↔ !F.sigma.val d e t x)”

def clauseFourLaws : ArithmeticSentence :=
  clauseFourSentence termGraph (letterDef 25) compoundInputTest substitutionTest resultFieldsTest

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def resultFields (d e t x : M) : Prop := length d=length e ∧ coordinate 0 d=coordinate 0 e ∧
  ∀ i<length e, i≠0 → substitutes (coordinate i d) (coordinate i e) t x

private theorem compoundInputFormula_sigma (T E : 𝚫₁.Semisentence 1) (L : 𝚺₁.Semisentence 2) (P A : 𝚺₁.Semisentence 3)
    (ht : ∀ t : M, T.sigma.val.Evalb ![t] ↔ term t) (he : ∀ e : M, E.sigma.val.Evalb ![e] ↔ equationOK e)
    (hl : ∀ l e : M, L.val.Evalb ![l,e] ↔ l=length e) (hp : ∀ p l e : M, P.val.Evalb ![p,l,e] ↔ p=primeProduct e l)
    (ha : ∀ h i e : M, A.val.Evalb ![h,i,e] ↔ h=coordinate i e) (e : M) :
    (compoundInputFormula T E L P A).sigma.val.Evalb ![e] ↔ compoundInput e := by
  simp [compoundInputFormula,compoundInput,ht,he,hl,hp,ha,numeral_eq_natCast_app]

private theorem compoundInputFormula_pi (T E : 𝚫₁.Semisentence 1) (L : 𝚺₁.Semisentence 2) (P A : 𝚺₁.Semisentence 3)
    (ht : ∀ t : M, T.pi.val.Evalb ![t] ↔ term t) (he : ∀ e : M, E.pi.val.Evalb ![e] ↔ equationOK e)
    (hl : ∀ l e : M, L.val.Evalb ![l,e] ↔ l=length e) (hp : ∀ p l e : M, P.val.Evalb ![p,l,e] ↔ p=primeProduct e l)
    (ha : ∀ h i e : M, A.val.Evalb ![h,i,e] ↔ h=coordinate i e) (e : M) :
    (compoundInputFormula T E L P A).pi.val.Evalb ![e] ↔ compoundInput e := by
  simp [compoundInputFormula,compoundInput,ht,he,hl,hp,ha,numeral_eq_natCast_app]
  intro _
  constructor
  · exact fun h => h _ _ _ rfl rfl rfl
  · rintro h _ _ _ rfl rfl rfl
    exact h

@[simp] theorem compoundInput_sigma (e : M) : compoundInputTest.sigma.val.Evalb ![e] ↔ compoundInput e :=
  compoundInputFormula_sigma termGraph equationTest lengthGraph prefixGraph componentGraph
    term_sigma equation_sigma lengthGraph_eval prefixGraph_eval componentGraph_eval e

@[simp] theorem compoundInput_pi (e : M) : compoundInputTest.pi.val.Evalb ![e] ↔ compoundInput e :=
  compoundInputFormula_pi termGraph equationTest lengthGraph prefixGraph componentGraph
    term_pi equation_pi lengthGraph_eval prefixGraph_eval componentGraph_eval e

private theorem resultFieldsFormula_sigma (L : 𝚺₁.Semisentence 2) (A : 𝚺₁.Semisentence 3) (S : 𝚫₁.Semisentence 4)
    (hl : ∀ l e : M, L.val.Evalb ![l,e] ↔ l=length e) (ha : ∀ a i e : M, A.val.Evalb ![a,i,e] ↔ a=coordinate i e)
    (hs : ∀ d e t x : M, S.sigma.val.Evalb ![d,e,t,x] ↔ substitutes d e t x) (d e t x : M) :
    (resultFieldsFormula L A S).sigma.val.Evalb ![d,e,t,x] ↔ resultFields d e t x := by
  simp [resultFieldsFormula,resultFields,hl,ha,hs]

private theorem resultFieldsFormula_pi (L : 𝚺₁.Semisentence 2) (A : 𝚺₁.Semisentence 3) (S : 𝚫₁.Semisentence 4)
    (hl : ∀ l e : M, L.val.Evalb ![l,e] ↔ l=length e) (ha : ∀ a i e : M, A.val.Evalb ![a,i,e] ↔ a=coordinate i e)
    (hs : ∀ d e t x : M, S.pi.val.Evalb ![d,e,t,x] ↔ substitutes d e t x) (d e t x : M) :
    (resultFieldsFormula L A S).pi.val.Evalb ![d,e,t,x] ↔ resultFields d e t x := by
  simp [resultFieldsFormula,resultFields,hl,ha,hs]
  constructor
  · exact fun h => h _ _ _ _ rfl rfl rfl rfl
  · rintro h _ _ _ _ rfl rfl rfl rfl
    exact h

@[simp] theorem resultFields_sigma (d e t x : M) : resultFieldsTest.sigma.val.Evalb ![d,e,t,x] ↔ resultFields d e t x :=
  resultFieldsFormula_sigma lengthGraph componentGraph substitutionTest lengthGraph_eval componentGraph_eval substitution_sigma d e t x

@[simp] theorem resultFields_pi (d e t x : M) : resultFieldsTest.pi.val.Evalb ![d,e,t,x] ↔ resultFields d e t x :=
  resultFieldsFormula_pi lengthGraph componentGraph substitutionTest lengthGraph_eval componentGraph_eval substitution_pi d e t x

private theorem clauseFourSentence_eval (T V I : 𝚫₁.Semisentence 1) (S F : 𝚫₁.Semisentence 4)
    (ht : ∀ t : M, T.sigma.val.Evalb ![t] ↔ term t) (hv : ∀ x : M, V.sigma.val.Evalb ![x] ↔ letter 25 x)
    (his : ∀ e : M, I.sigma.val.Evalb ![e] ↔ compoundInput e) (hip : ∀ e : M, I.pi.val.Evalb ![e] ↔ compoundInput e)
    (hs : ∀ d e t x : M, S.sigma.val.Evalb ![d,e,t,x] ↔ substitutes d e t x)
    (hfs : ∀ d e t x : M, F.sigma.val.Evalb ![d,e,t,x] ↔ resultFields d e t x)
    (hfp : ∀ d e t x : M, F.pi.val.Evalb ![d,e,t,x] ↔ resultFields d e t x) :
    M↓[ℒₒᵣ] ⊧ clauseFourSentence T V I S F := by
  simpa [models_iff,clauseFourSentence,ht,hv,his,hip,hs,hfs,hfp,resultFields] using
    (substitutes_clause_four (M := M))

end Models

theorem clauseFour_PA : 𝗣𝗔 ⊢ clauseFourLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact clauseFourSentence_eval termGraph (letterDef 25) compoundInputTest substitutionTest resultFieldsTest
    (term_sigma (M := M)) (letter_sigma 25) compoundInput_sigma compoundInput_pi substitution_sigma resultFields_sigma resultFields_pi

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (d e t x : M)
    (ht : term t) (hx : letter 25 x) (he : compoundInput e) :
    substitutionTest.pi.val.Evalb ![d,e,t,x] ↔ length d=length e ∧ coordinate 0 d=coordinate 0 e ∧
      ∀ i<length e, i≠0 → substitutes (coordinate i d) (coordinate i e) t x :=
  (substitution_pi d e t x).trans (substitutes_clause_four d e t x ht hx he)

#print axioms prime_of_isPrime
#print axioms primeProduct_full
#print axioms substitutionValue_pos
#print axioms clauseFour_PA

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
