/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneSubstitutionTablePA
public import CategoricalEssentialIncompleteness.V46KleeneEquationInferences

/-! # Substitution, variable occurrence and unary inference

In Kleene's *Introduction to Metamathematics*, §56, pp. 277–278, Df7
substitutes a term for a variable in a term or equation. Df8 detects an
occurrence by substituting the zero symbol. Df9 substitutes a numeral for
an occurring variable in a premise equation. The variable number is less
than the premise number and the numeral number is less than the conclusion
number.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
open KleeneEquational.Arithmetic

def substitutionFormula (T V E : 𝚫₁.Semisentence 1) (S : 𝚺₁.Semisentence 4) : 𝚫₁.Semisentence 4 := .mkDelta
  (.mkSigma “d e t x. !T.sigma.val t ∧ !V.sigma.val x ∧ (!T.sigma.val e ∨ !E.sigma.val e) ∧ !S.val d e x t”)
  (.mkPi “d e t x. !T.pi.val t ∧ !V.pi.val x ∧ (!T.pi.val e ∨ !E.pi.val e) ∧ ∀ y, !S.val y e x t → d=y”)

def substitutionTest : 𝚫₁.Semisentence 4 :=
  substitutionFormula termGraph (letterDef 25) equationTest substitutionValueGraph

def occurrenceFormula (V T E : 𝚫₁.Semisentence 1) (S : 𝚺₁.Semisentence 4) : 𝚫₁.Semisentence 2 := .mkDelta
  (.mkSigma “e x. !V.sigma.val x ∧ (!T.sigma.val e ∨ !E.sigma.val e) ∧ ∃ y, !S.val y e x 21 ∧ y≠e”)
  (.mkPi “e x. !V.pi.val x ∧ (!T.pi.val e ∨ !E.pi.val e) ∧ ∀ y, !S.val y e x 21 → y≠e”)

def occurrenceTest : 𝚫₁.Semisentence 2 := occurrenceFormula (letterDef 25) termGraph equationTest substitutionValueGraph

def numeralCodeFormula (N : 𝚺₁.Semisentence 2) : 𝚫₁.Semisentence 1 := .mkDelta
  (.mkSigma “c. ∃ i<c+1, !N.val c i”)
  (.mkPi “c. ∃ i<c+1, ∀ d, !N.val d i → c=d”)

def numeralCodeTest : 𝚫₁.Semisentence 1 := numeralCodeFormula numeralGraph

def unaryInferenceFormula (E : 𝚫₁.Semisentence 1) (O : 𝚫₁.Semisentence 2)
    (N : 𝚫₁.Semisentence 1) (S : 𝚫₁.Semisentence 4) : 𝚫₁.Semisentence 2 := .mkDelta
  (.mkSigma “c d. !E.sigma.val d ∧ ∃ x<d, ∃ n<c, !O.sigma.val d x ∧ !N.sigma.val n ∧ !S.sigma.val c d n x”)
  (.mkPi “c d. !E.pi.val d ∧ ∃ x<d, ∃ n<c, !O.pi.val d x ∧ !N.pi.val n ∧ !S.pi.val c d n x”)

def unaryInferenceTest : 𝚫₁.Semisentence 2 :=
  unaryInferenceFormula equationTest occurrenceTest numeralCodeTest substitutionTest

def unaryInferenceSentence (E : 𝚫₁.Semisentence 1) (O U : 𝚫₁.Semisentence 2)
    (N : 𝚫₁.Semisentence 1) (S : 𝚫₁.Semisentence 4) : ArithmeticSentence :=
  “(∀ c d, !U.sigma.val c d ↔ !U.pi.val c d) ∧
    ∀ c d, !U.sigma.val c d ↔
      (!E.sigma.val d ∧ ∃ x<d, ∃ n<c, !O.sigma.val d x ∧ !N.sigma.val n ∧ !S.sigma.val c d n x)”

def unaryInferenceLaws : ArithmeticSentence :=
  unaryInferenceSentence equationTest occurrenceTest unaryInferenceTest numeralCodeTest substitutionTest

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def substitutes (d e t x : M) : Prop :=
  term t ∧ letter 25 x ∧ (term e ∨ equationOK e) ∧ d=substitutionValue x t e

def occurs (e x : M) : Prop :=
  letter 25 x ∧ (term e ∨ equationOK e) ∧ substitutionValue x 21 e ≠ e

def numeralCode (c : M) : Prop := ∃ i<c+1, c=numeralValue i

def unaryStep (c d : M) : Prop :=
  equationOK d ∧ ∃ x<d, ∃ n<c, occurs d x ∧ numeralCode n ∧ substitutes c d n x

private theorem substitutionFormula_sigma (T V E : 𝚫₁.Semisentence 1) (S : 𝚺₁.Semisentence 4)
    (ht : ∀ a : M, T.sigma.val.Evalb ![a] ↔ term a)
    (hv : ∀ a : M, V.sigma.val.Evalb ![a] ↔ letter 25 a)
    (he : ∀ a : M, E.sigma.val.Evalb ![a] ↔ equationOK a)
    (hs : ∀ y e x t : M, S.val.Evalb ![y,e,x,t] ↔ y=substitutionValue x t e) (d e t x : M) :
    (substitutionFormula T V E S).sigma.val.Evalb ![d,e,t,x] ↔ substitutes d e t x := by
  simp [substitutionFormula,substitutes,ht,hv,he,hs]

private theorem substitutionFormula_pi (T V E : 𝚫₁.Semisentence 1) (S : 𝚺₁.Semisentence 4)
    (ht : ∀ a : M, T.pi.val.Evalb ![a] ↔ term a)
    (hv : ∀ a : M, V.pi.val.Evalb ![a] ↔ letter 25 a)
    (he : ∀ a : M, E.pi.val.Evalb ![a] ↔ equationOK a)
    (hs : ∀ y e x t : M, S.val.Evalb ![y,e,x,t] ↔ y=substitutionValue x t e) (d e t x : M) :
    (substitutionFormula T V E S).pi.val.Evalb ![d,e,t,x] ↔ substitutes d e t x := by
  simp [substitutionFormula,substitutes,ht,hv,he,hs]

@[simp] theorem substitution_sigma (d e t x : M) : substitutionTest.sigma.val.Evalb ![d,e,t,x] ↔ substitutes d e t x :=
  substitutionFormula_sigma termGraph (letterDef 25) equationTest substitutionValueGraph
    term_sigma (letter_sigma 25) equation_sigma substitutionValueGraph_eval d e t x

@[simp] theorem substitution_pi (d e t x : M) : substitutionTest.pi.val.Evalb ![d,e,t,x] ↔ substitutes d e t x :=
  substitutionFormula_pi termGraph (letterDef 25) equationTest substitutionValueGraph
    term_pi (letter_pi 25) equation_pi substitutionValueGraph_eval d e t x

private theorem occurrenceFormula_sigma (V T E : 𝚫₁.Semisentence 1) (S : 𝚺₁.Semisentence 4)
    (hv : ∀ a : M, V.sigma.val.Evalb ![a] ↔ letter 25 a)
    (ht : ∀ a : M, T.sigma.val.Evalb ![a] ↔ term a)
    (he : ∀ a : M, E.sigma.val.Evalb ![a] ↔ equationOK a)
    (hs : ∀ y e x t : M, S.val.Evalb ![y,e,x,t] ↔ y=substitutionValue x t e) (e x : M) :
    (occurrenceFormula V T E S).sigma.val.Evalb ![e,x] ↔ occurs e x := by
  simp [occurrenceFormula,occurs,hv,ht,he,hs,numeral_eq_natCast_app]

private theorem occurrenceFormula_pi (V T E : 𝚫₁.Semisentence 1) (S : 𝚺₁.Semisentence 4)
    (hv : ∀ a : M, V.pi.val.Evalb ![a] ↔ letter 25 a)
    (ht : ∀ a : M, T.pi.val.Evalb ![a] ↔ term a)
    (he : ∀ a : M, E.pi.val.Evalb ![a] ↔ equationOK a)
    (hs : ∀ y e x t : M, S.val.Evalb ![y,e,x,t] ↔ y=substitutionValue x t e) (e x : M) :
    (occurrenceFormula V T E S).pi.val.Evalb ![e,x] ↔ occurs e x := by
  simp [occurrenceFormula,occurs,hv,ht,he,hs,numeral_eq_natCast_app]

@[simp] theorem occurrence_sigma (e x : M) : occurrenceTest.sigma.val.Evalb ![e,x] ↔ occurs e x :=
  occurrenceFormula_sigma (letterDef 25) termGraph equationTest substitutionValueGraph
    (letter_sigma 25) term_sigma equation_sigma substitutionValueGraph_eval e x

@[simp] theorem occurrence_pi (e x : M) : occurrenceTest.pi.val.Evalb ![e,x] ↔ occurs e x :=
  occurrenceFormula_pi (letterDef 25) termGraph equationTest substitutionValueGraph
    (letter_pi 25) term_pi equation_pi substitutionValueGraph_eval e x

private theorem numeralCodeFormula_sigma (N : 𝚺₁.Semisentence 2)
    (hn : ∀ d i : M, N.val.Evalb ![d,i] ↔ d=numeralValue i) (c : M) :
    (numeralCodeFormula N).sigma.val.Evalb ![c] ↔ numeralCode c := by
  simp [numeralCodeFormula,numeralCode,hn]

private theorem numeralCodeFormula_pi (N : 𝚺₁.Semisentence 2)
    (hn : ∀ d i : M, N.val.Evalb ![d,i] ↔ d=numeralValue i) (c : M) :
    (numeralCodeFormula N).pi.val.Evalb ![c] ↔ numeralCode c := by
  simp [numeralCodeFormula,numeralCode,hn]

@[simp] theorem numeralCode_sigma (c : M) : numeralCodeTest.sigma.val.Evalb ![c] ↔ numeralCode c :=
  numeralCodeFormula_sigma numeralGraph numeralGraph_eval c

@[simp] theorem numeralCode_pi (c : M) : numeralCodeTest.pi.val.Evalb ![c] ↔ numeralCode c :=
  numeralCodeFormula_pi numeralGraph numeralGraph_eval c

private theorem unaryInferenceFormula_sigma (E : 𝚫₁.Semisentence 1) (O : 𝚫₁.Semisentence 2)
    (N : 𝚫₁.Semisentence 1) (S : 𝚫₁.Semisentence 4)
    (he : ∀ a : M, E.sigma.val.Evalb ![a] ↔ equationOK a)
    (ho : ∀ e x : M, O.sigma.val.Evalb ![e,x] ↔ occurs e x)
    (hn : ∀ a : M, N.sigma.val.Evalb ![a] ↔ numeralCode a)
    (hs : ∀ c d n x : M, S.sigma.val.Evalb ![c,d,n,x] ↔ substitutes c d n x) (c d : M) :
    (unaryInferenceFormula E O N S).sigma.val.Evalb ![c,d] ↔ unaryStep c d := by
  simp [unaryInferenceFormula,unaryStep,he,ho,hn,hs]

private theorem unaryInferenceFormula_pi (E : 𝚫₁.Semisentence 1) (O : 𝚫₁.Semisentence 2)
    (N : 𝚫₁.Semisentence 1) (S : 𝚫₁.Semisentence 4)
    (he : ∀ a : M, E.pi.val.Evalb ![a] ↔ equationOK a)
    (ho : ∀ e x : M, O.pi.val.Evalb ![e,x] ↔ occurs e x)
    (hn : ∀ a : M, N.pi.val.Evalb ![a] ↔ numeralCode a)
    (hs : ∀ c d n x : M, S.pi.val.Evalb ![c,d,n,x] ↔ substitutes c d n x) (c d : M) :
    (unaryInferenceFormula E O N S).pi.val.Evalb ![c,d] ↔ unaryStep c d := by
  simp [unaryInferenceFormula,unaryStep,he,ho,hn,hs]

@[simp] theorem unaryInference_sigma (c d : M) : unaryInferenceTest.sigma.val.Evalb ![c,d] ↔ unaryStep c d :=
  unaryInferenceFormula_sigma equationTest occurrenceTest numeralCodeTest substitutionTest
    equation_sigma occurrence_sigma numeralCode_sigma substitution_sigma c d

@[simp] theorem unaryInference_pi (c d : M) : unaryInferenceTest.pi.val.Evalb ![c,d] ↔ unaryStep c d :=
  unaryInferenceFormula_pi equationTest occurrenceTest numeralCodeTest substitutionTest
    equation_pi occurrence_pi numeralCode_pi substitution_pi c d

private theorem unaryInferenceSentence_eval (E : 𝚫₁.Semisentence 1) (O U : 𝚫₁.Semisentence 2)
    (N : 𝚫₁.Semisentence 1) (S : 𝚫₁.Semisentence 4)
    (he : ∀ a : M, E.sigma.val.Evalb ![a] ↔ equationOK a)
    (ho : ∀ e x : M, O.sigma.val.Evalb ![e,x] ↔ occurs e x)
    (hus : ∀ c d : M, U.sigma.val.Evalb ![c,d] ↔ unaryStep c d)
    (hup : ∀ c d : M, U.pi.val.Evalb ![c,d] ↔ unaryStep c d)
    (hn : ∀ a : M, N.sigma.val.Evalb ![a] ↔ numeralCode a)
    (hs : ∀ c d n x : M, S.sigma.val.Evalb ![c,d,n,x] ↔ substitutes c d n x) :
    M↓[ℒₒᵣ] ⊧ unaryInferenceSentence E O U N S := by
  simp [models_iff,unaryInferenceSentence,he,ho,hus,hup,hn,hs,unaryStep]

theorem occurs_iff_not_substitutes (e x : M) :
    occurs e x ↔ letter 25 x ∧ (term e ∨ equationOK e) ∧ ¬substitutes e e 21 x := by
  have hzero : term (21:M) := (term_iff _).mpr (Or.inl rfl)
  unfold occurs substitutes
  constructor
  · rintro ⟨hx,he,hn⟩
    exact ⟨hx,he,fun h => hn h.2.2.2.symm⟩
  · rintro ⟨hx,he,hn⟩
    exact ⟨hx,he,fun h => hn ⟨hzero,hx,he,h.symm⟩⟩

end Models

theorem substitutes_nat (d e t x : ℕ) : substitutes d e t x ↔ substitution d e t x := by
  simp only [substitutes,substitution,term_nat,letter_nat,variableSymbol,equationOK_nat,substitutionValue_nat]

theorem occurs_nat (e x : ℕ) : occurs e x ↔ containsVariable e x := by
  simp only [occurs,containsVariable,term_nat,letter_nat,variableSymbol,zeroSymbol,equationOK_nat,substitutionValue_nat]

theorem numeralCode_nat (c : ℕ) : numeralCode c ↔ isNumeral c := by
  change (∃ i : ℕ, i<c+1 ∧ c=numeralValue i) ↔ ∃ i : ℕ, Nat.le i c ∧ numeral i=c
  simp only [Nat.lt_succ_iff,numeralValue_nat]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

theorem unaryStep_nat (c d : ℕ) : unaryStep c d ↔ unaryInference c d := by
  simp only [unaryStep,unaryInference,equationOK_nat,occurs_nat,numeralCode_nat,substitutes_nat]
  refine and_congr_right fun hd => ?_
  constructor
  · rintro ⟨x,hx,n,hn,ho,hnum,h⟩
    exact ⟨x,hx,n,hn,ho,hnum,h.2.2.2⟩
  · rintro ⟨x,hx,n,hn,ho,hnum,heq⟩
    obtain ⟨i,hi0,hi⟩ := hnum
    have ht : isTerm n := hi ▸ isTerm_numeral i
    exact ⟨x,hx,n,hn,ho,⟨i,hi0,hi⟩,
      ht,ho.1,Or.inr hd,heq⟩

theorem unaryInference_PA : 𝗣𝗔 ⊢ unaryInferenceLaws := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact unaryInferenceSentence_eval equationTest occurrenceTest unaryInferenceTest numeralCodeTest substitutionTest
    (equation_sigma (M := M)) occurrence_sigma unaryInference_sigma unaryInference_pi numeralCode_sigma substitution_sigma

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
