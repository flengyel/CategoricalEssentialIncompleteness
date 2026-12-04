/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneSubstitutionOperandsPA

/-! # The course-of-values substitution table for Kleene's Df7

The entry at an expression number records the result of substituting a given
term for a given variable. At a compound expression, every operand number
is smaller than the expression number. The product for Df7 can therefore
read the substituted operands from earlier entries.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates

def substitutionStepFormula (V : 𝚫₁.Semisentence 1) (C : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 5 :=
  .mkSigma “y e s x t. (e=x ∧ y=t) ∨
    (e≠x ∧ (((e=23 ∨ !V.sigma.val e) ∧ y=e) ∨ (e≠23 ∧ ¬!V.pi.val e ∧ !C.val y e s)))”

def substitutionStepGraph : 𝚺₁.Semisentence 5 := substitutionStepFormula (letterDef 25) compoundGraph

def tableNext (S : 𝚺₁.Semisentence 5) (C : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 5 :=
  .mkSigma “b s e x t. ∃ y, !S.val y e s x t ∧ !C.val b s y”

def substitutionTableBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “b x t. b=0”
  succ := tableNext substitutionStepGraph concatDef

abbrev substitutionTableGraph := substitutionTableBlueprint.resultDef

def substitutionValueFormula (B : 𝚺₁.Semisentence 4) (S : 𝚺₁.Semisentence 5) : 𝚺₁.Semisentence 4 :=
  .mkSigma “y e x t. ∃ b, !B.val b e x t ∧ !S.val y e b x t”

def substitutionValueGraph : 𝚺₁.Semisentence 4 := substitutionValueFormula substitutionTableGraph substitutionStepGraph

def substitutionTotal (S : 𝚺₁.Semisentence 4) : ArithmeticSentence := “∀ e x t, ∃! y, !S.val y e x t”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance

def stepValue (x t e s : M) : M :=
  if e=x then t else if e=23 ∨ letter 25 e then e else compoundValue e s

private theorem substitutionStepFormula_eval (V : 𝚫₁.Semisentence 1) (C : 𝚺₁.Semisentence 3)
    (hs : ∀ e : M, V.sigma.val.Evalb ![e] ↔ letter 25 e)
    (hp : ∀ e : M, V.pi.val.Evalb ![e] ↔ letter 25 e)
    (hc : ∀ y e s : M, C.val.Evalb ![y,e,s] ↔ y=compoundValue e s) (y e s x t : M) :
    (substitutionStepFormula V C).val.Evalb ![y,e,s,x,t] ↔ y=stepValue x t e s := by
  have hf : (substitutionStepFormula V C).val.Evalb ![y,e,s,x,t] ↔
      (e=x ∧ y=t) ∨ (e≠x ∧ (((e=23 ∨ letter 25 e) ∧ y=e) ∨
        (e≠23 ∧ ¬letter 25 e ∧ y=compoundValue e s))) := by
    simp [substitutionStepFormula,hs,hp,hc,numeral_eq_natCast_app]
  rw [hf]
  by_cases hx : e=x
  · simp [hx,stepValue]
  · rw [stepValue,ite_eq_right hx]
    by_cases h : e=23 ∨ letter 25 e
    · rw [ite_eq_left h]
      constructor
      · rintro (⟨he,_⟩ | ⟨_,ha | hb⟩)
        · exact (hx he).elim
        · exact ha.2
        · exact (h.elim hb.1 hb.2.1).elim
      · intro hy
        exact .inr ⟨hx,.inl ⟨h,hy⟩⟩
    · rw [ite_eq_right h]
      constructor
      · rintro (⟨he,_⟩ | ⟨_,ha | hb⟩)
        · exact (hx he).elim
        · exact (h ha.1).elim
        · exact hb.2.2
      · intro hy
        exact .inr ⟨hx,.inr ⟨fun he => h (.inl he),fun hv => h (.inr hv),hy⟩⟩

@[simp] theorem substitutionStepGraph_eval (y e s x t : M) :
    substitutionStepGraph.val.Evalb ![y,e,s,x,t] ↔ y=stepValue x t e s :=
  substitutionStepFormula_eval (letterDef 25) compoundGraph (letter_sigma 25) (letter_pi 25) compoundGraph_eval y e s x t

theorem tableNext_eval (S : 𝚺₁.Semisentence 5) (C : 𝚺₁.Semisentence 3)
    (hs : ∀ y e s x t : M, S.val.Evalb ![y,e,s,x,t] ↔ y=stepValue x t e s)
    (hc : ∀ b s y : M, C.val.Evalb ![b,s,y] ↔ b=concat s y) (v : Fin 5 → M) :
    (tableNext S C).val.Evalb v ↔ v 0=concat (v 1) (stepValue (v 3) (v 4) (v 2) (v 1)) := by
  simp [tableNext,Matrix.comp_vecCons'',hs,hc]

def substitutionTableConstruction : PR.Construction M substitutionTableBlueprint where
  zero _ := 0
  succ v e s := concat s (stepValue (v 0) (v 1) e s)
  zero_defined := .mk fun v => by simp [substitutionTableBlueprint]
  succ_defined := .mk fun v => tableNext_eval substitutionStepGraph concatDef substitutionStepGraph_eval
    (fun _ _ _ => concat_defined.iff) v

def valueTable (x t e : M) : M := substitutionTableConstruction.result ![x,t] e

@[simp] theorem substitutionTableGraph_eval (b e x t : M) :
    substitutionTableGraph.val.Evalb ![b,e,x,t] ↔ b=valueTable x t e :=
  substitutionTableConstruction.result_defined_iff ![b,e,x,t]

@[simp] theorem valueTable_zero (x t : M) : valueTable x t 0 = 0 := by
  simp [valueTable,substitutionTableConstruction]

@[simp] theorem valueTable_succ (x t e : M) :
    valueTable x t (e+1) = concat (valueTable x t e) (stepValue x t e (valueTable x t e)) := by
  simp [valueTable,substitutionTableConstruction]

def substitutionValue (x t e : M) : M := stepValue x t e (valueTable x t e)

private theorem substitutionValueFormula_eval (B : 𝚺₁.Semisentence 4) (S : 𝚺₁.Semisentence 5)
    (hb : ∀ b e x t : M, B.val.Evalb ![b,e,x,t] ↔ b=valueTable x t e)
    (hs : ∀ y e b x t : M, S.val.Evalb ![y,e,b,x,t] ↔ y=stepValue x t e b) (y e x t : M) :
    (substitutionValueFormula B S).val.Evalb ![y,e,x,t] ↔ y=substitutionValue x t e := by
  simp [substitutionValueFormula,Matrix.comp_vecCons'',hb,hs,substitutionValue]

@[simp] theorem substitutionValueGraph_eval (y e x t : M) :
    substitutionValueGraph.val.Evalb ![y,e,x,t] ↔ y=substitutionValue x t e :=
  substitutionValueFormula_eval substitutionTableGraph substitutionStepGraph substitutionTableGraph_eval
    substitutionStepGraph_eval y e x t

theorem valueTable_length (x t e : M) : len (valueTable x t e) = e := by
  induction e using ISigma1.sigma1_succ_induction
  · let B : 𝚺₁.Semiformula M 4 := substitutionTableGraph.rew Rew.emb
    let L : 𝚺₁.Semiformula M 2 := lenDef.rew Rew.emb
    exact ⟨.mkSigma “e. ∃ b, !B.val b e &x &t ∧ !L.val e b”,by intro v; simp [B,L,eq_comm]⟩
  case zero => rw [valueTable_zero, len_nil]
  case succ e ih => rw [valueTable_succ, len_concat, ih]

theorem valueTable_entry (x t a e : M) (ha : a<e) : nth (valueTable x t e) a = substitutionValue x t a := by
  have h : ∀ e : M, a<e → nth (valueTable x t e) a = substitutionValue x t a := by
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · let B : 𝚺₁.Semiformula M 4 := substitutionTableGraph.rew Rew.emb
      let N : 𝚺₁.Semiformula M 3 := nthDef.rew Rew.emb
      let y := substitutionValue x t a
      exact ⟨.mkSigma “k. &a<k → ∃ b, !B.val b k &x &t ∧ !N.val &y b &a”,by intro v; simp [B,N,y,eq_comm]⟩
    case zero => simp
    case succ k ih =>
      intro hk
      rcases lt_or_eq_of_le (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp hk) with hlt | rfl
      · rw [valueTable_succ,concat_nth_lt _ _ (by rw [valueTable_length]; exact hlt)]
        exact ih hlt
      · rw [valueTable_succ]
        exact concat_nth_len' _ _ (valueTable_length _ _ _)
  exact h e ha

theorem substitutionValue_self (x t : M) : substitutionValue x t x = t := by simp [substitutionValue,stepValue]

theorem substitutionValue_atom (x t e : M) (hx : e≠x) (ha : e=23 ∨ letter 25 e) :
    substitutionValue x t e = e := by simp [substitutionValue,stepValue,hx,ha]

theorem substitutionValue_compound (x t e : M) (hx : e≠x) (ha : ¬(e=23 ∨ letter 25 e)) :
    substitutionValue x t e = compoundValue e (valueTable x t e) := by simp [substitutionValue,stepValue,hx,ha]

theorem substituted_operand (x t e i : M) (he : 0<e) :
    nth (valueTable x t e) (coordinate i e) = substitutionValue x t (coordinate i e) :=
  valueTable_entry x t (coordinate i e) e (coordinate_lt he i)

private theorem substitutionTotal_eval (S : 𝚺₁.Semisentence 4)
    (hs : ∀ y e x t : M, S.val.Evalb ![y,e,x,t] ↔ y=substitutionValue x t e) :
    M↓[ℒₒᵣ] ⊧ substitutionTotal S := by
  simp [models_iff,substitutionTotal,hs]

end Models

private def finiteTable : List ℕ → ℕ
  | [] => 0
  | a :: rest => adjoin a (finiteTable rest)

private theorem finiteTable_nth (table : List ℕ) (i : ℕ) :
    nth (finiteTable table) i = previousSubstitution table i := by
  induction table generalizing i with
  | nil => simp [finiteTable,previousSubstitution]
  | cons x rest ih =>
    cases i with
    | zero => simp [finiteTable,previousSubstitution]
    | succ i => simpa [finiteTable,previousSubstitution] using ih i

private theorem finiteTable_snoc (table : List ℕ) (a : ℕ) :
    finiteTable (table ++ [a]) = concat (finiteTable table) a := by
  induction table with
  | nil => simp [finiteTable]
  | cons x rest ih => simp only [List.cons_append,finiteTable,concat_adjoin,ih]

private theorem stepValue_nat (x t e : ℕ) (table : List ℕ) :
    stepValue x t e (finiteTable table) = substitutionStep x t e table := by
  simp only [stepValue,substitutionStep,zeroSymbol,variableSymbol,letter_nat,
    compoundValue_nat e (finiteTable table) table (finiteTable_nth table)]

private theorem valueTable_nat (x t e : ℕ) : valueTable x t e = finiteTable (substitutionTable x t e) := by
  induction e with
  | zero => simp [finiteTable,substitutionTable]
  | succ e ih => rw [valueTable_succ,ih,stepValue_nat,substitutionTable,finiteTable_snoc]

theorem substitutionValue_nat (x t e : ℕ) : substitutionValue x t e = substitute x t e := by
  rw [substitutionValue,valueTable_nat,stepValue_nat,substitute]

theorem substitutionTotal_PA : 𝗣𝗔 ⊢ substitutionTotal substitutionValueGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact substitutionTotal_eval substitutionValueGraph (substitutionValueGraph_eval (M := M))

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
