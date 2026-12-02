/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneUnaryInferencePA

/-! # Replacement in a closed equation

In Kleene's Df10 (§56, p. 278), the numerical premise equates a function
application on numerals with a numeral. The second premise is closed. The
deduced equation keeps its left side. One context term, with number below
that of the closed premise, contains the variable with symbol number 25.
Substitution of the two sides of the numerical premise in this same term
gives the old and new right sides.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic

def numericalAppFormula (L : 𝚺₁.Semisentence 2) (P A : 𝚺₁.Semisentence 3)
    (F N : 𝚫₁.Semisentence 1) : 𝚫₁.Semisentence 1 := .mkDelta
  (.mkSigma “l. ∃ k p h, !L.val k l ∧ !P.val p k l ∧ !A.val h 0 l ∧ 0<k ∧ l=p ∧
    !F.sigma.val h ∧ ∀ i<k, i≠0 → ∃ d, !A.val d i l ∧ !N.sigma.val d”)
  (.mkPi “l. ∀ k p h, !L.val k l → !P.val p k l → !A.val h 0 l → 0<k ∧ l=p ∧
    !F.pi.val h ∧ ∀ i<k, i≠0 → ∀ d, !A.val d i l → !N.pi.val d”)

def numericalAppTest : 𝚫₁.Semisentence 1 :=
  numericalAppFormula lengthGraph prefixGraph componentGraph (letterDef 29) numeralCodeTest

def numericalEquationFormula (E F N : 𝚫₁.Semisentence 1) (A : 𝚺₁.Semisentence 3) : 𝚫₁.Semisentence 1 := .mkDelta
  (.mkSigma “e. !E.sigma.val e ∧ ∃ l r, !A.val l 1 e ∧ !A.val r 2 e ∧ !F.sigma.val l ∧ !N.sigma.val r”)
  (.mkPi “e. !E.pi.val e ∧ ∀ l r, !A.val l 1 e → !A.val r 2 e → !F.pi.val l ∧ !N.pi.val r”)

def numericalEquationTest : 𝚫₁.Semisentence 1 :=
  numericalEquationFormula equationTest numericalAppTest numeralCodeTest componentGraph

def closedEquationFormula (E : 𝚫₁.Semisentence 1) (O : 𝚫₁.Semisentence 2) : 𝚫₁.Semisentence 1 := .mkDelta
  (.mkSigma “d. !E.sigma.val d ∧ ∀ x<d, ¬!O.pi.val d x”)
  (.mkPi “d. !E.pi.val d ∧ ∀ x<d, ¬!O.sigma.val d x”)

def closedEquationTest : 𝚫₁.Semisentence 1 := closedEquationFormula equationTest occurrenceTest

def contextFormula (T : 𝚫₁.Semisentence 1) (O : 𝚫₁.Semisentence 2) (S : 𝚫₁.Semisentence 4) :
    𝚫₁.Semisentence 5 := .mkDelta
  (.mkSigma “d q l r b. ∃ u<d, !T.sigma.val u ∧ !O.sigma.val u 25 ∧
    !S.sigma.val q u l 25 ∧ !S.sigma.val b u r 25”)
  (.mkPi “d q l r b. ∃ u<d, !T.pi.val u ∧ !O.pi.val u 25 ∧
    !S.pi.val q u l 25 ∧ !S.pi.val b u r 25”)

def contextTest : 𝚫₁.Semisentence 5 := contextFormula termGraph occurrenceTest substitutionTest

def binaryInferenceFormula (N C : 𝚫₁.Semisentence 1) (A E : 𝚺₁.Semisentence 3)
    (H : 𝚫₁.Semisentence 5) : 𝚫₁.Semisentence 3 := .mkDelta
  (.mkSigma “c d e. !N.sigma.val e ∧ !C.sigma.val d ∧ ∃ p q l r b, !A.val p 1 d ∧ !A.val q 2 d ∧
    !A.val l 1 e ∧ !A.val r 2 e ∧ !A.val b 2 c ∧ !E.val c p b ∧ !H.sigma.val d q l r b”)
  (.mkPi “c d e. !N.pi.val e ∧ !C.pi.val d ∧ ∀ p q l r b k, !A.val p 1 d → !A.val q 2 d →
    !A.val l 1 e → !A.val r 2 e → !A.val b 2 c → !E.val k p b → c=k ∧ !H.pi.val d q l r b”)

def binaryInferenceTest : 𝚫₁.Semisentence 3 :=
  binaryInferenceFormula numericalEquationTest closedEquationTest componentGraph equationGraph contextTest

def binaryInferenceSentence (B : 𝚫₁.Semisentence 3) (N C T : 𝚫₁.Semisentence 1)
    (O : 𝚫₁.Semisentence 2) (A E : 𝚺₁.Semisentence 3) (S : 𝚫₁.Semisentence 4) : ArithmeticSentence :=
  “(∀ c d e, !B.sigma.val c d e ↔ !B.pi.val c d e) ∧
    ∀ c d e, !B.sigma.val c d e ↔
    (!N.sigma.val e ∧ !C.sigma.val d ∧ ∃ p q l r b, !A.val p 1 d ∧ !A.val q 2 d ∧
      !A.val l 1 e ∧ !A.val r 2 e ∧ !A.val b 2 c ∧ !E.val c p b ∧
      ∃ u<d, !T.sigma.val u ∧ !O.sigma.val u 25 ∧ !S.sigma.val q u l 25 ∧ !S.sigma.val b u r 25)”

def binaryInferenceLaws : ArithmeticSentence :=
  binaryInferenceSentence binaryInferenceTest numericalEquationTest closedEquationTest termGraph
    occurrenceTest componentGraph equationGraph substitutionTest

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def numericalApp (l : M) : Prop :=
  0<length l ∧ l=primeProduct l (length l) ∧ letter 29 (coordinate 0 l) ∧
    ∀ i<length l, i≠0 → numeralCode (coordinate i l)

def numericalEq (e : M) : Prop :=
  equationOK e ∧ numericalApp (coordinate 1 e) ∧ numeralCode (coordinate 2 e)

def closedEq (d : M) : Prop := equationOK d ∧ ∀ x<d, ¬occurs d x

def hasContext (d q l r b : M) : Prop :=
  ∃ u<d, term u ∧ occurs u 25 ∧ substitutes q u l 25 ∧ substitutes b u r 25

def binaryStep (c d e : M) : Prop :=
  numericalEq e ∧ closedEq d ∧ c=equationNumber (coordinate 1 d) (coordinate 2 c) ∧
    hasContext d (coordinate 2 d) (coordinate 1 e) (coordinate 2 e) (coordinate 2 c)

private theorem numericalAppFormula_sigma (L : 𝚺₁.Semisentence 2) (P A : 𝚺₁.Semisentence 3)
    (F N : 𝚫₁.Semisentence 1) (hl : ∀ k l : M, L.val.Evalb ![k,l] ↔ k=length l)
    (hp : ∀ p k l : M, P.val.Evalb ![p,k,l] ↔ p=primeProduct l k)
    (ha : ∀ a i l : M, A.val.Evalb ![a,i,l] ↔ a=coordinate i l)
    (hf : ∀ h : M, F.sigma.val.Evalb ![h] ↔ letter 29 h)
    (hn : ∀ d : M, N.sigma.val.Evalb ![d] ↔ numeralCode d) (l : M) :
    (numericalAppFormula L P A F N).sigma.val.Evalb ![l] ↔ numericalApp l := by
  simp [numericalAppFormula,numericalApp,hl,hp,ha,hf,hn]

private theorem numericalAppFormula_pi (L : 𝚺₁.Semisentence 2) (P A : 𝚺₁.Semisentence 3)
    (F N : 𝚫₁.Semisentence 1) (hl : ∀ k l : M, L.val.Evalb ![k,l] ↔ k=length l)
    (hp : ∀ p k l : M, P.val.Evalb ![p,k,l] ↔ p=primeProduct l k)
    (ha : ∀ a i l : M, A.val.Evalb ![a,i,l] ↔ a=coordinate i l)
    (hf : ∀ h : M, F.pi.val.Evalb ![h] ↔ letter 29 h)
    (hn : ∀ d : M, N.pi.val.Evalb ![d] ↔ numeralCode d) (l : M) :
    (numericalAppFormula L P A F N).pi.val.Evalb ![l] ↔ numericalApp l := by
  simp [numericalAppFormula,numericalApp,hl,hp,ha,hf,hn]
  constructor
  · exact fun h => h _ _ _ rfl rfl rfl
  · rintro h _ _ _ rfl rfl rfl
    exact h

@[simp] theorem numericalApp_sigma (l : M) : numericalAppTest.sigma.val.Evalb ![l] ↔ numericalApp l :=
  numericalAppFormula_sigma lengthGraph prefixGraph componentGraph (letterDef 29) numeralCodeTest
    lengthGraph_eval prefixGraph_eval componentGraph_eval (letter_sigma 29) numeralCode_sigma l

@[simp] theorem numericalApp_pi (l : M) : numericalAppTest.pi.val.Evalb ![l] ↔ numericalApp l :=
  numericalAppFormula_pi lengthGraph prefixGraph componentGraph (letterDef 29) numeralCodeTest
    lengthGraph_eval prefixGraph_eval componentGraph_eval (letter_pi 29) numeralCode_pi l

private theorem numericalEquationFormula_sigma (E F N : 𝚫₁.Semisentence 1) (A : 𝚺₁.Semisentence 3)
    (he : ∀ e : M, E.sigma.val.Evalb ![e] ↔ equationOK e) (hf : ∀ l : M, F.sigma.val.Evalb ![l] ↔ numericalApp l)
    (hn : ∀ r : M, N.sigma.val.Evalb ![r] ↔ numeralCode r)
    (ha : ∀ x i e : M, A.val.Evalb ![x,i,e] ↔ x=coordinate i e) (e : M) :
    (numericalEquationFormula E F N A).sigma.val.Evalb ![e] ↔ numericalEq e := by
  simp [numericalEquationFormula,numericalEq,he,hf,hn,ha]

private theorem numericalEquationFormula_pi (E F N : 𝚫₁.Semisentence 1) (A : 𝚺₁.Semisentence 3)
    (he : ∀ e : M, E.pi.val.Evalb ![e] ↔ equationOK e) (hf : ∀ l : M, F.pi.val.Evalb ![l] ↔ numericalApp l)
    (hn : ∀ r : M, N.pi.val.Evalb ![r] ↔ numeralCode r)
    (ha : ∀ x i e : M, A.val.Evalb ![x,i,e] ↔ x=coordinate i e) (e : M) :
    (numericalEquationFormula E F N A).pi.val.Evalb ![e] ↔ numericalEq e := by
  simp [numericalEquationFormula,numericalEq,he,hf,hn,ha]

@[simp] theorem numericalEquation_sigma (e : M) : numericalEquationTest.sigma.val.Evalb ![e] ↔ numericalEq e :=
  numericalEquationFormula_sigma equationTest numericalAppTest numeralCodeTest componentGraph
    equation_sigma numericalApp_sigma numeralCode_sigma componentGraph_eval e

@[simp] theorem numericalEquation_pi (e : M) : numericalEquationTest.pi.val.Evalb ![e] ↔ numericalEq e :=
  numericalEquationFormula_pi equationTest numericalAppTest numeralCodeTest componentGraph
    equation_pi numericalApp_pi numeralCode_pi componentGraph_eval e

private theorem closedEquationFormula_sigma (E : 𝚫₁.Semisentence 1) (O : 𝚫₁.Semisentence 2)
    (he : ∀ d : M, E.sigma.val.Evalb ![d] ↔ equationOK d)
    (ho : ∀ d x : M, O.pi.val.Evalb ![d,x] ↔ occurs d x) (d : M) :
    (closedEquationFormula E O).sigma.val.Evalb ![d] ↔ closedEq d := by
  simp [closedEquationFormula,closedEq,he,ho]

private theorem closedEquationFormula_pi (E : 𝚫₁.Semisentence 1) (O : 𝚫₁.Semisentence 2)
    (he : ∀ d : M, E.pi.val.Evalb ![d] ↔ equationOK d)
    (ho : ∀ d x : M, O.sigma.val.Evalb ![d,x] ↔ occurs d x) (d : M) :
    (closedEquationFormula E O).pi.val.Evalb ![d] ↔ closedEq d := by
  simp [closedEquationFormula,closedEq,he,ho]

@[simp] theorem closedEquation_sigma (d : M) : closedEquationTest.sigma.val.Evalb ![d] ↔ closedEq d :=
  closedEquationFormula_sigma equationTest occurrenceTest equation_sigma occurrence_pi d

@[simp] theorem closedEquation_pi (d : M) : closedEquationTest.pi.val.Evalb ![d] ↔ closedEq d :=
  closedEquationFormula_pi equationTest occurrenceTest equation_pi occurrence_sigma d

private theorem contextFormula_sigma (T : 𝚫₁.Semisentence 1) (O : 𝚫₁.Semisentence 2) (S : 𝚫₁.Semisentence 4)
    (ht : ∀ u : M, T.sigma.val.Evalb ![u] ↔ term u) (ho : ∀ u x : M, O.sigma.val.Evalb ![u,x] ↔ occurs u x)
    (hs : ∀ y e t x : M, S.sigma.val.Evalb ![y,e,t,x] ↔ substitutes y e t x) (d q l r b : M) :
    (contextFormula T O S).sigma.val.Evalb ![d,q,l,r,b] ↔ hasContext d q l r b := by
  simp [contextFormula,hasContext,ht,ho,hs,numeral_eq_natCast_app]

private theorem contextFormula_pi (T : 𝚫₁.Semisentence 1) (O : 𝚫₁.Semisentence 2) (S : 𝚫₁.Semisentence 4)
    (ht : ∀ u : M, T.pi.val.Evalb ![u] ↔ term u) (ho : ∀ u x : M, O.pi.val.Evalb ![u,x] ↔ occurs u x)
    (hs : ∀ y e t x : M, S.pi.val.Evalb ![y,e,t,x] ↔ substitutes y e t x) (d q l r b : M) :
    (contextFormula T O S).pi.val.Evalb ![d,q,l,r,b] ↔ hasContext d q l r b := by
  simp [contextFormula,hasContext,ht,ho,hs,numeral_eq_natCast_app]

@[simp] theorem context_sigma (d q l r b : M) : contextTest.sigma.val.Evalb ![d,q,l,r,b] ↔ hasContext d q l r b :=
  contextFormula_sigma termGraph occurrenceTest substitutionTest term_sigma occurrence_sigma substitution_sigma d q l r b

@[simp] theorem context_pi (d q l r b : M) : contextTest.pi.val.Evalb ![d,q,l,r,b] ↔ hasContext d q l r b :=
  contextFormula_pi termGraph occurrenceTest substitutionTest term_pi occurrence_pi substitution_pi d q l r b

private theorem binaryInferenceFormula_sigma (N C : 𝚫₁.Semisentence 1) (A E : 𝚺₁.Semisentence 3) (H : 𝚫₁.Semisentence 5)
    (hn : ∀ e : M, N.sigma.val.Evalb ![e] ↔ numericalEq e) (hc : ∀ d : M, C.sigma.val.Evalb ![d] ↔ closedEq d)
    (ha : ∀ a i e : M, A.val.Evalb ![a,i,e] ↔ a=coordinate i e)
    (he : ∀ c l b : M, E.val.Evalb ![c,l,b] ↔ c=equationNumber l b)
    (hh : ∀ d q l r b : M, H.sigma.val.Evalb ![d,q,l,r,b] ↔ hasContext d q l r b) (c d e : M) :
    (binaryInferenceFormula N C A E H).sigma.val.Evalb ![c,d,e] ↔ binaryStep c d e := by
  simp [binaryInferenceFormula,binaryStep,Matrix.comp_vecCons'',hn,hc,ha,he,hh]

private theorem binaryInferenceFormula_pi (N C : 𝚫₁.Semisentence 1) (A E : 𝚺₁.Semisentence 3) (H : 𝚫₁.Semisentence 5)
    (hn : ∀ e : M, N.pi.val.Evalb ![e] ↔ numericalEq e) (hc : ∀ d : M, C.pi.val.Evalb ![d] ↔ closedEq d)
    (ha : ∀ a i e : M, A.val.Evalb ![a,i,e] ↔ a=coordinate i e)
    (he : ∀ c l b : M, E.val.Evalb ![c,l,b] ↔ c=equationNumber l b)
    (hh : ∀ d q l r b : M, H.pi.val.Evalb ![d,q,l,r,b] ↔ hasContext d q l r b) (c d e : M) :
    (binaryInferenceFormula N C A E H).pi.val.Evalb ![c,d,e] ↔ binaryStep c d e := by
  simp [binaryInferenceFormula,binaryStep,Matrix.comp_vecCons'',hn,hc,ha,he,hh]
  intro _ _
  constructor
  · exact fun h => h _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
  · rintro h _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    exact h

@[simp] theorem binaryInference_sigma (c d e : M) : binaryInferenceTest.sigma.val.Evalb ![c,d,e] ↔ binaryStep c d e :=
  binaryInferenceFormula_sigma numericalEquationTest closedEquationTest componentGraph equationGraph contextTest
    numericalEquation_sigma closedEquation_sigma componentGraph_eval equationGraph_eval context_sigma c d e

@[simp] theorem binaryInference_pi (c d e : M) : binaryInferenceTest.pi.val.Evalb ![c,d,e] ↔ binaryStep c d e :=
  binaryInferenceFormula_pi numericalEquationTest closedEquationTest componentGraph equationGraph contextTest
    numericalEquation_pi closedEquation_pi componentGraph_eval equationGraph_eval context_pi c d e

private theorem binaryInferenceSentence_eval (B : 𝚫₁.Semisentence 3) (N C T : 𝚫₁.Semisentence 1)
    (O : 𝚫₁.Semisentence 2) (A E : 𝚺₁.Semisentence 3) (S : 𝚫₁.Semisentence 4)
    (hbs : ∀ c d e : M, B.sigma.val.Evalb ![c,d,e] ↔ binaryStep c d e)
    (hbp : ∀ c d e : M, B.pi.val.Evalb ![c,d,e] ↔ binaryStep c d e)
    (hn : ∀ e : M, N.sigma.val.Evalb ![e] ↔ numericalEq e) (hc : ∀ d : M, C.sigma.val.Evalb ![d] ↔ closedEq d)
    (ht : ∀ u : M, T.sigma.val.Evalb ![u] ↔ term u) (ho : ∀ u x : M, O.sigma.val.Evalb ![u,x] ↔ occurs u x)
    (ha : ∀ a i e : M, A.val.Evalb ![a,i,e] ↔ a=coordinate i e)
    (he : ∀ c l b : M, E.val.Evalb ![c,l,b] ↔ c=equationNumber l b)
    (hs : ∀ y e t x : M, S.sigma.val.Evalb ![y,e,t,x] ↔ substitutes y e t x) :
    M↓[ℒₒᵣ] ⊧ binaryInferenceSentence B N C T O A E S := by
  simp [models_iff,binaryInferenceSentence,hbs,hbp,hn,hc,ht,ho,ha,he,hs,binaryStep,hasContext,numeral_eq_natCast_app]

theorem hasContext_values (d q l r b : M) (hl : term l) (hr : term r) :
    hasContext d q l r b ↔ ∃ u<d, term u ∧ occurs u 25 ∧
      substitutionValue 25 l u=q ∧ substitutionValue 25 r u=b := by
  unfold hasContext
  refine exists_congr fun u => and_congr_right fun _ => and_congr_right fun hu => and_congr_right fun ho => ?_
  exact and_congr
    ⟨fun h => h.2.2.2.symm,fun h => ⟨hl,ho.1,Or.inl hu,h.symm⟩⟩
    ⟨fun h => h.2.2.2.symm,fun h => ⟨hr,ho.1,Or.inl hu,h.symm⟩⟩

theorem binaryStep_values (c d e : M) : binaryStep c d e ↔
    numericalEq e ∧ closedEq d ∧ c=equationNumber (coordinate 1 d) (coordinate 2 c) ∧
      ∃ u<d, term u ∧ occurs u 25 ∧ substitutionValue 25 (coordinate 1 e) u=coordinate 2 d ∧
        substitutionValue 25 (coordinate 2 e) u=coordinate 2 c := by
  unfold binaryStep
  exact and_congr_right fun hn => and_congr_right fun _ => and_congr_right fun _ =>
    hasContext_values _ _ _ _ _ hn.1.2.1 hn.1.2.2

end Models

theorem numericalApp_nat (l : ℕ) : numericalApp l ↔
    0<tupleLength l ∧ l=tuple (entries l) ∧ symbolTest functionSymbol subscriptSymbol (component 0 l) ∧
      ∀ a∈(entries l).tail, isNumeral a := by
  simp only [numericalApp,length_nat,prefix_nat,coordinate_nat,letter_nat,numeralCode_nat,functionSymbol]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h a ha
    obtain ⟨i,hi,hi0,rfl⟩ := (entries_tail_iff l a).mp ha
    exact h i hi hi0
  · intro h i hi hi0
    exact h _ ((entries_tail_iff l _).mpr ⟨i,hi,hi0,rfl⟩)

theorem numericalEq_nat (e : ℕ) : numericalEq e ↔ numericalEquation e := by
  simp only [numericalEq,numericalEquation,equationOK_nat,coordinate_nat,numericalApp_nat,numeralCode_nat,and_assoc]

theorem closedEq_nat (d : ℕ) : closedEq d ↔ closedEquation d := by
  simp only [closedEq,closedEquation,equationOK_nat,occurs_nat]

theorem binaryStep_nat (c d e : ℕ) : binaryStep c d e ↔ binaryInference c d e := by
  rw [binaryStep_values]
  simp only [binaryInference,numericalEq_nat,closedEq_nat,coordinate_nat,
    equationNumber_nat,term_nat,occurs_nat,substitutionValue_nat,variableSymbol]

theorem binaryInference_PA : 𝗣𝗔 ⊢ binaryInferenceLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact binaryInferenceSentence_eval binaryInferenceTest numericalEquationTest closedEquationTest termGraph
    occurrenceTest componentGraph equationGraph substitutionTest (binaryInference_sigma (M := M))
    binaryInference_pi numericalEquation_sigma closedEquation_sigma term_sigma occurrence_sigma componentGraph_eval
    equationGraph_eval substitution_sigma

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
