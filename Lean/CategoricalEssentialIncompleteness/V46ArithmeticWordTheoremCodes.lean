/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticWordCodes

/-! # Double negation and the set of theorem codes in Section 8.3

In the printed arithmetic numbering a theorem word ending in two negation
records has a sentence word before those records. Applying modus ponens to
the two classical implications gives equivalence of theorem membership. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits

namespace CategoricalEssentialIncompleteness.V46.ArithmeticWordCodes
open SyntacticPredicates SyntacticLists NamedArithmeticSignature SyntaxLabelRecords
open SyntacticSyntax SyntacticNamedHilbert

private theorem last_negation {s : ℕ} (c : Constructor bound) (l : ℕ) (a : Fin c.arity → ℕ)
    (h : negate s = fromPolynomialWord bound
      (Coding.constructor c.hasFormulaSort (if c.hasFormulaSort then formulaShape variableSymbols relationSymbols bound
        else termShape variableSymbols functionSymbols bound) (rootInput c l a))) : c = .negation := by
  rw [printed_constructor 𝗣𝗔 variableSymbols functionSymbols relationSymbols bound c l a] at h
  have e := congrArg (toPolynomialWord bound) h
  simp only [negate,negationSuffix,to_snoc] at e
  have sameRecord := (Words.snoc_injective _ _ _ _ e).2
  exact ((Constructor.polynomialRecord_eq_iff _ _ _ _).mp sameRecord).1.symm

private theorem formula_of_negate {s : ℕ} (φ : NamedArithmeticSignature.Formula) (hs : negate s = word φ) :
    ∃ ψ : NamedArithmeticSignature.Formula, φ = .neg ψ ∧ s = word ψ := by
  cases φ with
  | equal r t =>
    have wrong := last_negation (.equality) 0 ![termCode r,termCode t] hs
    cases wrong
  | relation k p args =>
    have wrong : Constructor.relationSymbol k = (.negation : Constructor bound) := by
      apply last_negation (s := s) (.relationSymbol k) p.val (fun i => termCode (args i))
      fin_cases k <;> exact hs
    cases wrong
  | neg ψ =>
    exact ⟨ψ,rfl,negate_strictMono.injective (hs.trans (negate_formula ψ).symm)⟩
  | imp φ ψ =>
    have wrong := last_negation .implication 0 ![formulaCode φ,formulaCode ψ] hs
    cases wrong
  | all x ψ =>
    have wrong := last_negation .quantifier x (fun _ => formulaCode ψ) hs
    cases wrong

theorem negate_mem_formulaCodes (s : ℕ) : negate s ∈ FormulaCodes ↔ s ∈ FormulaCodes := by
  constructor
  · intro h
    obtain ⟨φ, equal⟩ := (mem_formulaCodes_iff _).mp h
    obtain ⟨ψ, _, rfl⟩ := formula_of_negate φ equal.symm
    exact word_mem_formulaCodes ψ
  · intro h
    obtain ⟨φ, rfl⟩ := (mem_formulaCodes_iff s).mp h
    rw [negate_formula]
    exact word_mem_formulaCodes _

theorem negate_mem_sentenceCodes (s : ℕ) : negate s ∈ SentenceCodes ↔ s ∈ SentenceCodes := by
  constructor
  · intro h
    obtain ⟨φ, closed, equal⟩ := (mem_sentenceCodes_iff _).mp h
    obtain ⟨ψ, rfl, rfl⟩ := formula_of_negate φ equal.symm
    exact (word_mem_sentenceCodes ψ).mpr closed
  · intro h
    obtain ⟨φ, closed, rfl⟩ := (mem_sentenceCodes_iff s).mp h
    rw [negate_formula]
    exact (word_mem_sentenceCodes (.neg φ)).mpr closed

private theorem apply_implication (Γ : Carrier) {φ ψ : NamedArithmeticSignature.Formula}
    (implication : SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound Γ (.imp φ ψ))
    (h : NamedTheoryObservations.FiniteDerivation Γ φ) : NamedTheoryObservations.FiniteDerivation Γ ψ := by
  let p := pairPoint 𝗣𝗔 ℕ (formulaPoint functionSymbols relationSymbols bound φ)
    (formulaPoint functionSymbols relationSymbols bound ψ)
  let D := SyntacticFiniteNamedDerivations.Derives 𝗣𝗔 variableSymbols functionSymbols relationSymbols bound Γ ℕ
  have left : D ((F 𝗣𝗔 ℕ).map prod.fst p) := by
    rw [pairPoint_fst]
    exact h
  have right : D ((F 𝗣𝗔 ℕ).map
      (plainCategoricalSyntax 𝗣𝗔 variableSymbols functionSymbols relationSymbols bound).implicationConstructor p) := by
    rw [implication_point]
    exact native_derives _ _ _ _ implication
  have mp := SyntacticFiniteNamedDerivations.modus_ponens 𝗣𝗔 variableSymbols functionSymbols relationSymbols bound Γ ℕ
    p left right
  erw [pairPoint_snd] at mp
  exact mp

theorem sentence_double_negation (Γ : Carrier) (φ : NamedArithmeticSignature.Formula) (closed : φ.freeVariables = []) :
    word φ ∈ theoremCodes Γ ↔ negate (negate (word φ)) ∈ theoremCodes Γ := by
  simp only [negate_formula,word_mem_theoremCodes Γ φ closed,word_mem_theoremCodes Γ (.neg (.neg φ)) closed]
  exact ⟨apply_implication Γ (doubleNegation Γ φ).1,apply_implication Γ (doubleNegation Γ φ).2⟩

private theorem theorem_word (Γ : Carrier) {s : ℕ} (h : s ∈ theoremCodes Γ) :
    ∃ φ : NamedArithmeticSignature.Formula, φ.freeVariables = [] ∧ s = word φ := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨φ,hφ,rfl⟩ := NamedTheoryObservations.theoremSet_sentences Γ hw
  exact ⟨φ,hφ,rfl⟩

theorem double_negation_iff (Γ : Carrier) (s : ℕ) :
    s ∈ theoremCodes Γ ↔ negate (negate s) ∈ theoremCodes Γ := by
  constructor
  · intro h
    obtain ⟨φ,closed,rfl⟩ := theorem_word Γ h
    exact (sentence_double_negation Γ φ closed).mp h
  · intro h
    obtain ⟨φ,closed,last⟩ := theorem_word Γ h
    obtain ⟨ψ,rfl,previous⟩ := formula_of_negate φ last
    obtain ⟨χ,rfl,rfl⟩ := formula_of_negate ψ previous
    exact (sentence_double_negation Γ χ closed).mpr h

end CategoricalEssentialIncompleteness.V46.ArithmeticWordCodes
