/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import Mathlib.Data.Nat.Size
public import CategoricalEssentialIncompleteness.V46PrintedSyntaxDecidability
public import CategoricalEssentialIncompleteness.V46PrintedSubstitutionPrimitiveRecursion
public import CategoricalEssentialIncompleteness.V46NamedTheoryObservationsProofs

/-! # Negation on the arithmetic word codes of Section 8.3

A record prepended to a word occupies the low binary positions. Consequently
the second word in a concatenation starts at the first unoccupied position.
The formula and sentence predicates below use the constructor tags of Section 6. -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

namespace CategoricalEssentialIncompleteness.V46.ExponentialLists

theorem cons_nat (a s : ℕ) : cons a s = 2 ^ a * (2 * s + 1) := by
  have h : 0 < 2 ^ a * (2 * s + 1) := by positivity
  rw [cons, ExponentialPairing.code_nat, Nat.pred_eq_sub_one]
  omega

private theorem size_cons (a s : ℕ) : (cons a s).size = s.size + 1 + a := by
  have hodd : Nat.bit true s = 2 * s + 1 := by simp [Nat.bit_val]
  have hpos : Nat.bit true s ≠ 0 := by rw [hodd]; omega
  rw [cons_nat, Nat.mul_comm (2 ^ a), ← Nat.shiftLeft_eq_mul_pow, ← hodd,
    Nat.size_shiftLeft hpos, Nat.size_bit hpos]

theorem append_eq_add_mul_pow (s t : ℕ) : append s t = s + t * 2 ^ s.size := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    cases s with
    | zero => simp
    | succ v =>
      obtain ⟨a, w, rfl⟩ := ExponentialPairing.code_surjective v
      change append (cons a w) t = cons a w + t * 2 ^ (cons a w).size
      rw [append_cons, ih w (tail_lt_cons a w), size_cons, cons_nat, cons_nat,
        pow_add, pow_succ]
      ring

theorem size_isLeast (s : ℕ) : IsLeast {k : ℕ | s < 2 ^ k} s.size :=
  ⟨Nat.lt_size_self s, fun _ hk => Nat.size_le.mpr hk⟩

end CategoricalEssentialIncompleteness.V46.ExponentialLists

namespace CategoricalEssentialIncompleteness.V46.ArithmeticWordCodes

open NamedArithmeticSignature SyntaxLabelRecords SyntacticPredicates

/-- The singleton word containing the unlabelled negation record. -/
def negationSuffix : ℕ := ExponentialLists.cons ((Constructor.negation (d := bound)).record 0) 0

theorem negationSuffix_eq : negationSuffix = 16 := by
  norm_num [negationSuffix, Constructor.record, Constructor.tag, Constructor.labelled,
    ExponentialLists.cons_nat]

def negate (s : ℕ) : ℕ := ExponentialLists.append s negationSuffix

theorem negate_eq (s : ℕ) : negate s = s + negationSuffix * 2 ^ s.size :=
  ExponentialLists.append_eq_add_mul_pow s negationSuffix

theorem negate_at_least_power (s k : ℕ) (hk : IsLeast {j : ℕ | s < 2 ^ j} k) :
    negate s = s + negationSuffix * 2 ^ k := by
  rw [hk.unique (ExponentialLists.size_isLeast s), negate_eq]

theorem negate_primrec : Primrec negate :=
  ExponentialLists.encode_primrec.comp (SyntacticSyntax.NatVectors.append_primrec.comp
    ExponentialLists.decode_primrec (Primrec.const (ExponentialLists.decode negationSuffix)))

theorem negate_strictMono : StrictMono negate := by
  intro s t h
  rw [negate_eq, negate_eq]
  exact Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.size_le_size h.le)))

theorem lt_negate (s : ℕ) : s < negate s := by
  rw [negate_eq, negationSuffix_eq]
  have h : 0 < 16 * 2 ^ s.size := by positivity
  omega

/-- The printed constructor-record word of a named arithmetic formula. -/
def word (φ : NamedArithmeticSignature.Formula) : ℕ :=
  fromPolynomialWord bound (NamedArithmeticSignature.formulaCode φ)

theorem negate_formula (φ : NamedArithmeticSignature.Formula) :
    negate (word φ) = word (.neg φ) :=
  (printed_constructor 𝗣𝗔 variableSymbols functionSymbols relationSymbols bound
    .negation 0 (fun _ => NamedArithmeticSignature.formulaCode φ)).symm

theorem read_word (φ : NamedArithmeticSignature.Formula) :
    toPolynomialWord bound (word φ) = NamedArithmeticSignature.formulaCode φ :=
  to_from variableSymbols functionSymbols relationSymbols bound _
    ((SyntacticSyntax.Postfix.carrier_eval true termPolynomial formulaPolynomial _).mp
      (NamedPostfixEncoding.formulaCode_member φ)).1

theorem word_injective : Function.Injective word := by
  intro φ ψ equal
  apply NamedPostfixEncoding.formulaCode_injective
  simpa only [read_word] using congrArg (toPolynomialWord bound) equal

/-- The postfix parser accepts precisely these words at the formula sort. -/
def FormulaCodes : Set ℕ := {s | (printedCarrier bound variableSymbols functionSymbols
  relationSymbols true).val.Evalb ![s]}

def SentenceCodes : Set ℕ :=
  {s | s ∈ FormulaCodes ∧ occurrences functionSymbols relationSymbols bound s = 0}

private theorem written_formula (σ π : ℕ → Carrier) (d : ℕ)
    (φ : NamedFiniteSyntax.Formula (NamedPostfixEncoding.Symbols σ) (NamedPostfixEncoding.Symbols π) d) :
    (printedCarrier d variableSymbols σ π true).val.Evalb
      ![fromPolynomialWord d (NamedPostfixEncoding.formulaCode φ)] :=
  native_to_printed d variableSymbols σ π true _
    (NamedPostfixEncoding.formulaCode_member φ)

private theorem formulaCode_of_eval (s : ℕ)
    (h : (printedCarrier bound variableSymbols functionSymbols relationSymbols true).val.Evalb ![s]) :
    s ∈ FormulaCodes := h

theorem word_mem_formulaCodes (φ : NamedArithmeticSignature.Formula) : word φ ∈ FormulaCodes :=
  formulaCode_of_eval _ (written_formula functionSymbols relationSymbols bound φ)

theorem mem_formulaCodes_iff (s : ℕ) :
    s ∈ FormulaCodes ↔ ∃ φ : NamedArithmeticSignature.Formula, word φ = s := by
  constructor
  · intro h
    obtain ⟨coefficients, parsed⟩ :=
      (printedCarrier_eval bound variableSymbols functionSymbols relationSymbols true s).mp h
    obtain ⟨φ, hφ⟩ :=
      (NamedPostfixEncoding.standard_codes_surjective functionSymbols relationSymbols bound).2 _ parsed
    refine ⟨φ, ?_⟩
    exact (congrArg (fromPolynomialWord bound) hφ).trans
      (from_to variableSymbols functionSymbols relationSymbols bound s coefficients)
  · rintro ⟨φ, rfl⟩
    exact word_mem_formulaCodes φ

theorem word_mem_sentenceCodes (φ : NamedArithmeticSignature.Formula) :
    word φ ∈ SentenceCodes ↔ φ.freeVariables = [] := by
  change (_ ∧ ExponentialLists.encode (ConcreteNamedSubstitution.freeVariables
    variableSymbols functionSymbols relationSymbols bound (toPolynomialWord bound (word φ))) = 0) ↔ _
  rw [and_iff_right (word_mem_formulaCodes φ), read_word]
  rw [← ExponentialLists.encode_nil (M := ℕ), ExponentialLists.encode_injective.eq_iff]
  exact NamedPostfixEncoding.sentence_formulaCode_iff φ

theorem mem_sentenceCodes_iff (s : ℕ) :
    s ∈ SentenceCodes ↔ ∃ φ : NamedArithmeticSignature.Formula, φ.freeVariables = [] ∧ word φ = s := by
  constructor
  · intro h
    obtain ⟨φ, rfl⟩ := (mem_formulaCodes_iff s).mp h.1
    exact ⟨φ, (word_mem_sentenceCodes φ).mp h, rfl⟩
  · rintro ⟨φ, closed, rfl⟩
    exact (word_mem_sentenceCodes φ).mpr closed

private theorem symbol_tests :
    (∀ k ≤ bound, ComputablePred (fun x : ℕ => (functionSymbols k).val.Evalb ![x])) ∧
    (∀ k ≤ bound, ComputablePred (fun x : ℕ => (relationSymbols k).val.Evalb ![x])) := by
  have test (a : ℕ) : PrimrecPred (fun x : ℕ => x = a) :=
    Primrec.eq.comp Primrec.id (Primrec.const a)
  have empty : ComputablePred (fun _ : ℕ => False) := by
    refine ⟨inferInstance,?_⟩
    exact Computable.const false
  constructor
  · intro k _
    by_cases h : k = 0 ∨ k = 2
    · exact ((test 0).or (test 1)).computablePred.of_eq (fun x => by simp [functionSymbols, h])
    · exact empty.of_eq (fun x => by simp [functionSymbols, h])
  · intro k _
    by_cases h : k = 2
    · exact (test 1).computablePred.of_eq (fun x => by simp [relationSymbols, h])
    · exact empty.of_eq (fun x => by simp [relationSymbols, h])

theorem formulaCodes_computable : ComputablePred (· ∈ FormulaCodes) := by
  have all : ComputablePred (fun _ : ℕ => True) := ⟨inferInstance,Computable.const true⟩
  have variableTest : ComputablePred (fun x : ℕ => variableSymbols.val.Evalb ![x]) :=
    all.of_eq (fun x => by simp)
  exact computable_printed_carrier _ _ _ bound true
    (NumericalSyntaxMembership.postfix_membership _ _ _ _ variableTest symbol_tests.1 symbol_tests.2 true)

theorem sentenceCodes_computable : ComputablePred (· ∈ SentenceCodes) := by
  classical
  have closed := (Primrec.eq.comp (printed_occurrences_primrec functionSymbols relationSymbols bound)
    (Primrec.const 0)).computablePred
  apply Computable.computablePred
  apply (Primrec.and.to_comp.comp formulaCodes_computable.decide closed.decide).of_eq
  intro n
  by_cases h : n ∈ FormulaCodes <;> simp [SentenceCodes, h]

private def iterateNegation (φ : NamedArithmeticSignature.Formula) : ℕ → NamedArithmeticSignature.Formula
  | 0 => φ
  | n + 1 => .neg (iterateNegation φ n)

private theorem iterate_freeVariables (φ : NamedArithmeticSignature.Formula) (n : ℕ) :
    (iterateNegation φ n).freeVariables = φ.freeVariables := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem iterate_strictMono (φ : NamedArithmeticSignature.Formula) :
    StrictMono (fun n => word (iterateNegation φ n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (lt_negate _).trans_eq (negate_formula (iterateNegation φ n))

theorem infinitely_many_sentences : SentenceCodes.Infinite := by
  let φ : NamedArithmeticSignature.Formula := .equal NamedArithmeticSignature.zero NamedArithmeticSignature.zero
  apply Set.infinite_of_injective_forall_mem (iterate_strictMono φ).injective
  intro n
  exact (word_mem_sentenceCodes _).mpr (by rw [iterate_freeVariables]; simp [φ, NamedFiniteSyntax.Formula.freeVariables])

theorem infinitely_many_open_formulas (x : ℕ) : (FormulaCodes \ SentenceCodes).Infinite := by
  let φ : NamedArithmeticSignature.Formula := .equal (.var x) (.var x)
  apply Set.infinite_of_injective_forall_mem (iterate_strictMono φ).injective
  intro n
  refine ⟨word_mem_formulaCodes _, ?_⟩
  rw [word_mem_sentenceCodes, iterate_freeVariables]
  simp [φ, NamedFiniteSyntax.Formula.freeVariables, NamedFiniteSyntax.Term.freeVariables]

theorem infinitely_many_nonsentences : (SentenceCodesᶜ).Infinite :=
  Set.Infinite.mono (s := FormulaCodes \ SentenceCodes)
    (fun _ hw => hw.2) (infinitely_many_open_formulas 0)

/-- Printed sentence conclusions of finite derivations from the given axiom predicate. -/
def theoremCodes (Γ : Carrier) : Set ℕ :=
  fromPolynomialWord bound '' ArithmeticSentenceInseparability.theoremSet Γ

theorem theoremCodes_enumerable (Γ : Carrier) : REPred (· ∈ theoremCodes Γ) := by
  have source : REPred (fun p : ℕ × ℕ => p.2 ∈ ArithmeticSentenceInseparability.theoremSet Γ) :=
    REPred.comp Computable.snd (ArithmeticSentenceInseparability.theoremSet_enumerable Γ)
  have equal : PrimrecPred (fun p : ℕ × ℕ => fromPolynomialWord bound p.2 = p.1) :=
    Primrec.eq.comp ((fromWord_primrec bound).comp Primrec.snd) Primrec.fst
  exact (source.and equal.computablePred.to_re).projection

theorem word_mem_theoremCodes (Γ : Carrier) (φ : NamedArithmeticSignature.Formula)
    (hφ : φ.freeVariables = []) :
    word φ ∈ theoremCodes Γ ↔ NamedTheoryObservations.FiniteDerivation Γ φ := by
  rw [← NamedTheoryObservations.theoremSet_iff_finiteDerivation Γ φ hφ]
  constructor
  · rintro ⟨v, hv, he⟩
    obtain ⟨ψ, _, rfl⟩ := NamedTheoryObservations.theoremSet_sentences Γ hv
    have h := congrArg (toPolynomialWord bound) he
    change toPolynomialWord bound (word ψ) = toPolynomialWord bound (word φ) at h
    rw [read_word, read_word] at h
    exact h ▸ hv
  · exact fun h => ⟨_, h, rfl⟩

theorem word_theorem_iff (Γ : Carrier) (φ : NamedArithmeticSignature.Formula) (closed : φ.freeVariables = []) :
    word φ ∈ theoremCodes Γ ↔ (SyntacticGeneratedAxioms.literalTheoremCarrier 𝗣𝗔 variableSymbols
      functionSymbols relationSymbols bound Γ).val.Evalb (M := ℕ) ![NamedArithmeticSignature.formulaCode φ] :=
  (word_mem_theoremCodes Γ φ closed).trans
    ((NamedTheoryObservations.theoremSet_iff_finiteDerivation Γ φ closed).symm.trans
      (NamedTheoryObservations.theoremSet_iff_eval Γ _))

theorem doubleNegation (Γ : Carrier) (φ : NamedArithmeticSignature.Formula) :
    SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound Γ
      (.imp φ (.neg (.neg φ))) ∧
    SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound Γ
      (.imp (.neg (.neg φ)) φ) :=
  ⟨NamedHilbertPropositional.doubleNegIntro _ _ _ _ φ,
    NamedHilbertPropositional.doubleNegElim _ _ _ _ φ⟩

end CategoricalEssentialIncompleteness.V46.ArithmeticWordCodes
