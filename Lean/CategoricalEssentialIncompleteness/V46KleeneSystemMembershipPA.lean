/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneTermGrammarPA

/-! # Membership in an equational system inside PA

Df5 recognizes an equation with two terms as operands. Df6 requires a
nonempty system whose entries all satisfy Df5. An equation belongs to the
system when one of its actual prime coordinates equals the equation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic

def equationCodeFormula (P : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 3 :=
  .mkSigma “e l r. ∃ a b c, !P.val a 15 2 ∧ !P.val b l 3 ∧ !P.val c r 5 ∧ e=a*b*c”

def equationGraph : 𝚺₁.Semisentence 3 := equationCodeFormula powerGraph

def equationFormula (A E : 𝚺₁.Semisentence 3) (T : 𝚫₁.Semisentence 1) : 𝚫₁.Semisentence 1 := .mkDelta
  (.mkSigma “e. ∃ l r d, !A.val l 1 e ∧ !A.val r 2 e ∧ !E.val d l r ∧ d=e ∧ !T.sigma.val l ∧ !T.sigma.val r”)
  (.mkPi “e. ∀ l r d, !A.val l 1 e → !A.val r 2 e → !E.val d l r → d=e ∧ !T.pi.val l ∧ !T.pi.val r”)

def equationTest : 𝚫₁.Semisentence 1 := equationFormula componentGraph equationGraph termGraph

def systemFormula (L : 𝚺₁.Semisentence 2) (P A : 𝚺₁.Semisentence 3) (E : 𝚫₁.Semisentence 1) :
    𝚫₁.Semisentence 1 := .mkDelta
  (.mkSigma “z. ∃ l p, !L.val l z ∧ !P.val p l z ∧ p=z ∧ 0<l ∧ ∀ i<l, ∃ c, !A.val c i z ∧ !E.sigma.val c”)
  (.mkPi “z. ∀ l p, !L.val l z → !P.val p l z → p=z ∧ 0<l ∧ ∀ i<l, ∀ c, !A.val c i z → !E.pi.val c”)

def systemTest : 𝚫₁.Semisentence 1 := systemFormula lengthGraph prefixGraph componentGraph equationTest

def memberFormula (S : 𝚫₁.Semisentence 1) (L : 𝚺₁.Semisentence 2) (A : 𝚺₁.Semisentence 3) :
    𝚫₁.Semisentence 2 := .mkDelta
  (.mkSigma “z c. !S.sigma.val z ∧ ∃ l, !L.val l z ∧ ∃ i<l, !A.val c i z”)
  (.mkPi “z c. !S.pi.val z ∧ ∀ l, !L.val l z → ∃ i<l, ∀ d, !A.val d i z → c=d”)

def memberTest : 𝚫₁.Semisentence 2 := memberFormula systemTest lengthGraph componentGraph

def membershipSentence (B : 𝚫₁.Semisentence 2) (S : 𝚫₁.Semisentence 1)
    (L : 𝚺₁.Semisentence 2) (A : 𝚺₁.Semisentence 3) : ArithmeticSentence :=
  “(∀ z c, !B.sigma.val z c ↔ !B.pi.val z c) ∧
    ∀ z c, !B.sigma.val z c ↔ (!S.sigma.val z ∧ ∃ l, !L.val l z ∧ ∃ i<l, !A.val c i z)”

def membershipLaws : ArithmeticSentence := membershipSentence memberTest systemTest lengthGraph componentGraph

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def equationOK (e : M) : Prop :=
  equationNumber (coordinate 1 e) (coordinate 2 e)=e ∧ term (coordinate 1 e) ∧ term (coordinate 2 e)

def systemOK (z : M) : Prop :=
  primeProduct z (length z)=z ∧ 0<length z ∧ ∀ i<length z, equationOK (coordinate i z)

def memberAt (z c : M) : Prop := systemOK z ∧ ∃ i<length z, c=coordinate i z

private theorem equationCode_eval (P : 𝚺₁.Semisentence 3)
    (hp : ∀ v n b : M, P.val.Evalb ![v,n,b] ↔ v=power b n) (e l r : M) :
    (equationCodeFormula P).val.Evalb ![e,l,r] ↔ e=equationNumber l r := by
  simp [equationCodeFormula,hp,equationNumber,numeral_eq_natCast_app]

@[simp] theorem equationGraph_eval (e l r : M) : equationGraph.val.Evalb ![e,l,r] ↔ e=equationNumber l r :=
  equationCode_eval powerGraph powerGraph_eval e l r

private theorem equationFormula_sigma (A E : 𝚺₁.Semisentence 3) (T : 𝚫₁.Semisentence 1)
    (ha : ∀ d i z : M, A.val.Evalb ![d,i,z] ↔ d=coordinate i z)
    (he : ∀ d l r : M, E.val.Evalb ![d,l,r] ↔ d=equationNumber l r)
    (ht : ∀ a : M, T.sigma.val.Evalb ![a] ↔ term a) (e : M) :
    (equationFormula A E T).sigma.val.Evalb ![e] ↔ equationOK e := by
  simp [equationFormula,ha,he,ht,equationOK]

private theorem equationFormula_pi (A E : 𝚺₁.Semisentence 3) (T : 𝚫₁.Semisentence 1)
    (ha : ∀ d i z : M, A.val.Evalb ![d,i,z] ↔ d=coordinate i z)
    (he : ∀ d l r : M, E.val.Evalb ![d,l,r] ↔ d=equationNumber l r)
    (ht : ∀ a : M, T.pi.val.Evalb ![a] ↔ term a) (e : M) :
    (equationFormula A E T).pi.val.Evalb ![e] ↔ equationOK e := by
  simp [equationFormula,ha,he,ht,equationOK]
  constructor
  · intro h
    exact h _ _ _ rfl rfl rfl
  · rintro h _ _ _ rfl rfl rfl
    exact h

@[simp] theorem equation_sigma (e : M) : equationTest.sigma.val.Evalb ![e] ↔ equationOK e :=
  equationFormula_sigma componentGraph equationGraph termGraph componentGraph_eval equationGraph_eval term_sigma e

@[simp] theorem equation_pi (e : M) : equationTest.pi.val.Evalb ![e] ↔ equationOK e :=
  equationFormula_pi componentGraph equationGraph termGraph componentGraph_eval equationGraph_eval term_pi e

private theorem systemFormula_sigma (L : 𝚺₁.Semisentence 2) (P A : 𝚺₁.Semisentence 3) (E : 𝚫₁.Semisentence 1)
    (hl : ∀ l z : M, L.val.Evalb ![l,z] ↔ l=length z)
    (hp : ∀ p l z : M, P.val.Evalb ![p,l,z] ↔ p=primeProduct z l)
    (ha : ∀ d i z : M, A.val.Evalb ![d,i,z] ↔ d=coordinate i z)
    (he : ∀ c : M, E.sigma.val.Evalb ![c] ↔ equationOK c) (z : M) :
    (systemFormula L P A E).sigma.val.Evalb ![z] ↔ systemOK z := by
  simp [systemFormula,hl,hp,ha,he,systemOK]

private theorem systemFormula_pi (L : 𝚺₁.Semisentence 2) (P A : 𝚺₁.Semisentence 3) (E : 𝚫₁.Semisentence 1)
    (hl : ∀ l z : M, L.val.Evalb ![l,z] ↔ l=length z)
    (hp : ∀ p l z : M, P.val.Evalb ![p,l,z] ↔ p=primeProduct z l)
    (ha : ∀ d i z : M, A.val.Evalb ![d,i,z] ↔ d=coordinate i z)
    (he : ∀ c : M, E.pi.val.Evalb ![c] ↔ equationOK c) (z : M) :
    (systemFormula L P A E).pi.val.Evalb ![z] ↔ systemOK z := by
  simp [systemFormula,hl,hp,ha,he,systemOK]

@[simp] theorem system_sigma (z : M) : systemTest.sigma.val.Evalb ![z] ↔ systemOK z :=
  systemFormula_sigma lengthGraph prefixGraph componentGraph equationTest
    lengthGraph_eval prefixGraph_eval componentGraph_eval equation_sigma z

@[simp] theorem system_pi (z : M) : systemTest.pi.val.Evalb ![z] ↔ systemOK z :=
  systemFormula_pi lengthGraph prefixGraph componentGraph equationTest
    lengthGraph_eval prefixGraph_eval componentGraph_eval equation_pi z

private theorem memberFormula_sigma (S : 𝚫₁.Semisentence 1) (L : 𝚺₁.Semisentence 2) (A : 𝚺₁.Semisentence 3)
    (hs : ∀ z : M, S.sigma.val.Evalb ![z] ↔ systemOK z)
    (hl : ∀ l z : M, L.val.Evalb ![l,z] ↔ l=length z)
    (ha : ∀ d i z : M, A.val.Evalb ![d,i,z] ↔ d=coordinate i z) (z c : M) :
    (memberFormula S L A).sigma.val.Evalb ![z,c] ↔ memberAt z c := by
  simp [memberFormula,hs,hl,ha,memberAt]

private theorem memberFormula_pi (S : 𝚫₁.Semisentence 1) (L : 𝚺₁.Semisentence 2) (A : 𝚺₁.Semisentence 3)
    (hs : ∀ z : M, S.pi.val.Evalb ![z] ↔ systemOK z)
    (hl : ∀ l z : M, L.val.Evalb ![l,z] ↔ l=length z)
    (ha : ∀ d i z : M, A.val.Evalb ![d,i,z] ↔ d=coordinate i z) (z c : M) :
    (memberFormula S L A).pi.val.Evalb ![z,c] ↔ memberAt z c := by
  simp [memberFormula,hs,hl,ha,memberAt]

@[simp] theorem member_sigma (z c : M) : memberTest.sigma.val.Evalb ![z,c] ↔ memberAt z c :=
  memberFormula_sigma systemTest lengthGraph componentGraph system_sigma lengthGraph_eval componentGraph_eval z c

@[simp] theorem member_pi (z c : M) : memberTest.pi.val.Evalb ![z,c] ↔ memberAt z c :=
  memberFormula_pi systemTest lengthGraph componentGraph system_pi lengthGraph_eval componentGraph_eval z c

private theorem membershipSentence_eval (B : 𝚫₁.Semisentence 2) (S : 𝚫₁.Semisentence 1)
    (L : 𝚺₁.Semisentence 2) (A : 𝚺₁.Semisentence 3)
    (hbs : ∀ z c : M, B.sigma.val.Evalb ![z,c] ↔ memberAt z c)
    (hbp : ∀ z c : M, B.pi.val.Evalb ![z,c] ↔ memberAt z c)
    (hs : ∀ z : M, S.sigma.val.Evalb ![z] ↔ systemOK z)
    (hl : ∀ l z : M, L.val.Evalb ![l,z] ↔ l=length z)
    (ha : ∀ c i z : M, A.val.Evalb ![c,i,z] ↔ c=coordinate i z) :
    M↓[ℒₒᵣ] ⊧ membershipSentence B S L A := by
  simp [models_iff,membershipSentence,hbs,hbp,hs,hl,ha,memberAt]

end Models

theorem equationNumber_nat (l r : ℕ) : equationNumber l r=equation l r := by
  simp [equationNumber,power_nat,equation,fixedTriple,tuple,KleeneSystemCodes.primeTupleFrom,mul_assoc,eqSymbol]

theorem equationOK_nat (e : ℕ) : equationOK e ↔ isEquation e := by
  simp only [equationOK,coordinate_nat,equationNumber_nat,term_nat,isEquation]
  exact and_congr_left fun _ => eq_comm

theorem systemOK_nat (z : ℕ) : systemOK z ↔ isSystem z := by
  simp only [systemOK,length_nat,prefix_nat,coordinate_nat,equationOK_nat,isSystem]
  change (tuple (entries z)=z ∧ 0<tupleLength z ∧ _) ↔ _
  have hen : (entries z ≠ []) ↔ 0<tupleLength z := by
    simp only [List.ne_nil_iff_length_pos,entries,List.length_map,List.length_range]
  rw [hen]
  apply and_congr eq_comm (and_congr_right fun _ => ?_)
  constructor
  · intro h c hc
    obtain ⟨i,hi,rfl⟩ := (entries_mem_iff _ _).mp hc
    exact h i hi
  · intro h i hi
    exact h _ ((entries_mem_iff _ _).mpr ⟨i,hi,rfl⟩)

theorem memberAt_nat (z c : ℕ) : memberAt z c ↔ systemMember z c := by
  simp only [memberAt,systemOK_nat,length_nat,coordinate_nat,systemMember,entries_mem_iff]
  exact and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem membership_PA : 𝗣𝗔 ⊢ membershipLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact membershipSentence_eval memberTest systemTest lengthGraph componentGraph
    (member_sigma (M := M)) member_pi system_sigma lengthGraph_eval componentGraph_eval

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
