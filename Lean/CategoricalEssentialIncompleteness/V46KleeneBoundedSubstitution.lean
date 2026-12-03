/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedSubstitutionLocal
public import CategoricalEssentialIncompleteness.V46KleeneBoundedPrimePower

/-! # Bounded substitution and occurrence at the original expression numbers

The bounded prime valuation supplies the corresponding operands in the
two expressions. The remaining unary tests recognize variable letters,
terms, and equations. Df8 detects an occurrence by testing whether
substitution of the zero term leaves the expression fixed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSubstitution

def df7 (V T E : 𝚺₀.Semisentence 1) : 𝚺₀.Semisentence 4 :=
  substitution V T E BoundedPrimePower.valuation

def df8 (V T E : 𝚺₀.Semisentence 1) : 𝚺₀.Semisentence 2 :=
  let S := df7 V T E
  .mkSigma “e x. !V.val x ∧ (!T.val e ∨ !E.val e) ∧ ¬!S.val e e 21 x”

def comparisonSentence (V T E : 𝚺₀.Semisentence 1) (S : 𝚺₀.Semisentence 4) (O : 𝚺₀.Semisentence 2)
    (V' T' E' : 𝚫₁.Semisentence 1) (S' : 𝚫₁.Semisentence 4) (O' : 𝚫₁.Semisentence 2) : ArithmeticSentence :=
  “((∀ i, !V.val i ↔ !V'.sigma.val i) ∧ (∀ i, !T.val i ↔ !T'.sigma.val i) ∧
    (∀ i, !E.val i ↔ !E'.sigma.val i)) →
    (∀ d e t x, !S.val d e t x ↔ !S'.sigma.val d e t x) ∧ (∀ e x, !O.val e x ↔ !O'.sigma.val e x)”

def comparison (V T E : 𝚺₀.Semisentence 1) : ArithmeticSentence :=
  comparisonSentence V T E (df7 V T E) (df8 V T E)
    (letterDef 25) termGraph equationTest substitutionTest occurrenceTest

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance substitutionOutputSigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance
variable {V T E : 𝚺₀.Semisentence 1}

theorem df7_eval (hV : ∀ i : M, V.val.Evalb ![i] ↔ letter 25 i)
    (hT : ∀ i : M, T.val.Evalb ![i] ↔ term i)
    (hE : ∀ i : M, E.val.Evalb ![i] ↔ equationOK i) (d e t x : M) :
    (df7 V T E).val.Evalb ![d,e,t,x] ↔ substitutes d e t x :=
  substitution_eval hV hT hE (fun i n k => BoundedPrimePower.prime_coordinate i k n) d e t x

theorem df8_eval (hV : ∀ i : M, V.val.Evalb ![i] ↔ letter 25 i)
    (hT : ∀ i : M, T.val.Evalb ![i] ↔ term i)
    (hE : ∀ i : M, E.val.Evalb ![i] ↔ equationOK i) (e x : M) :
    (df8 V T E).val.Evalb ![e,x] ↔ occurs e x := by
  have hz : term (21:M) := (term_iff _).mpr (.inl rfl)
  unfold df8
  simp [hV,hT,hE,df7_eval hV hT hE,occurs,substitutes,hz,numeral_eq_natCast_app,eq_comm]
  tauto

private theorem comparison_eval (V T E : 𝚺₀.Semisentence 1) :
    M↓[ℒₒᵣ] ⊧ comparison V T E := by
  have h : ((∀ i : M, V.val.Evalb ![i] ↔ letter 25 i) ∧
      (∀ i : M, T.val.Evalb ![i] ↔ term i) ∧ (∀ i : M, E.val.Evalb ![i] ↔ equationOK i)) →
      (∀ d e t x : M, (df7 V T E).val.Evalb ![d,e,t,x] ↔ substitutes d e t x) ∧
      (∀ e x : M, (df8 V T E).val.Evalb ![e,x] ↔ occurs e x) := by
    rintro ⟨hv,ht,he⟩
    exact ⟨df7_eval hv ht he,df8_eval hv ht he⟩
  simpa [models_iff,comparison,comparisonSentence] using h

end Models

theorem comparison_PA (V T E : 𝚺₀.Semisentence 1) : 𝗣𝗔 ⊢ comparison V T E := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact comparison_eval (M := M) V T E

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSubstitution
