/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerRealClosedAxiomsSemantics
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Tactic.Ring

/-! # A recursive axiomatization of real closed ordered fields

The axioms assert that each positive element is a square and each
odd-degree polynomial has a root. Coefficients are universally quantified
in the second scheme, and the polynomial is written in Horner form.
An ordered field satisfies these axioms if and only if it is real closed,
for every interpretation of the additional constant symbols.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open Polynomial
open scoped BigOperators
namespace CategoricalEssentialIncompleteness.V46.Miller.RealClosedAxioms.Characterization
open OrderedFieldSyntax Semantics
universe u
variable {K : Type u} [Field K] [ord : LinearOrder K] [IsStrictOrderedRing K]
variable (constants : ℕ → K)

omit [IsStrictOrderedRing K] in
/-- Instantiate all the universal binders at the given assignment. -/
theorem close_elim (names : List ℕ) (φ : Formula) (ρ : ℕ → K)
    (h : Holds constants (close names φ) ρ) : Holds constants φ ρ := by
  induction names generalizing ρ with
  | nil => exact h
  | cons name names ih =>
      change ∀ x,Holds constants (close names φ) (Function.update ρ name x) at h
      simpa only [Function.update_eq_self] using ih _ (h (ρ name))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Appending `a` to a list of `n` coefficients in increasing order of degree
adds the monomial `a Xⁿ` to the polynomial. -/
theorem horner_append_singleton (coefficients : List K) (a : K) :
    hornerPolynomial (coefficients++[a])=
      hornerPolynomial coefficients+C a*X^coefficients.length := by
  induction coefficients with
  | nil => simp [hornerPolynomial]
  | cons b coefficients ih =>
      change C b+X*hornerPolynomial (coefficients++[a])=
        (C b+X*hornerPolynomial coefficients)+C a*X^(coefficients.length+1)
      rw [ih,pow_succ]
      ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem horner_range_sum (coefficients : ℕ → K) (n : ℕ) :
    hornerPolynomial ((List.range n).map coefficients)=
      ∑ i∈Finset.range n,C (coefficients i)*X^i := by
  induction n with
  | zero => simp [hornerPolynomial]
  | succ n ih =>
      rw [List.range_succ,List.map_append,List.map_cons,List.map_nil,
        horner_append_singleton,List.length_map,List.length_range,ih,Finset.sum_range_succ]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A polynomial `f` equals the Horner polynomial formed from its coefficients
in increasing order of degree, from zero through `f.natDegree`. -/
theorem horner_coefficients (f : K[X]) :
    hornerPolynomial ((List.range (f.natDegree+1)).map f.coeff)=f := by
  rw [horner_range_sum]
  exact f.as_sum_range_C_mul_X_pow.symm

omit [IsStrictOrderedRing K] in
/-- If every positive element is a square, every nonnegative element is a square,
since zero is its own square. -/
theorem isSquare_of_nonneg_of_positiveSquare
    (h : ∀ ρ : ℕ → K,Holds constants positiveSquare ρ) {x : K} (hx : @LE.le K ord.toPartialOrder.toPreorder.toLE 0 x) : IsSquare x := by
  have hs : ∀ x : K,0<x → ∃ y : K,y*y=x := by
    simpa [positiveSquare] using h (fun _ => 0)
  rcases eq_or_lt_of_le hx with hx | hx
  · subst x
    exact ⟨0,by simp⟩
  · obtain ⟨y,hy⟩ := hs x hx
    exact ⟨y,hy.symm⟩

omit [IsStrictOrderedRing K] in
/-- To obtain a root of an odd-degree polynomial of degree `d`, assign its
coefficients to variables `0,…,d` and apply the axiom of degree `d`.
The root variable has index `d + 1`. -/
theorem odd_root_of_oddSentences
    (h : ∀ n : ℕ,∀ ρ : ℕ → K,Holds constants (oddSentence n) ρ)
    (f : K[X]) (hf : Odd f.natDegree) : ∃ x : K,f.IsRoot x := by
  obtain ⟨n,hn⟩ := hf
  have hd : f.natDegree=2*n+1 := by omega
  have hf0 : f≠0 := by
    intro he
    rw [he,natDegree_zero] at hd
    omega
  have hleading : f.coeff (2*n+1)≠0 := by
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf0
  have hb : Holds constants (oddBody (2*n+1)) f.coeff :=
    close_elim constants (List.range (2*n+2)) (oddBody (2*n+1)) f.coeff (h n f.coeff)
  simp only [oddBody,holds_imp,holds_negation,holds_equal,value_var,value_zero,
    holds_existential] at hb
  obtain ⟨x,hx⟩ := hb hleading
  rw [value_horner_update] at hx
  have hcoeff : hornerPolynomial ((List.range (2*n+1+1)).map f.coeff)=f := by
    rw [← hd]
    exact horner_coefficients f
  rw [hcoeff] at hx
  exact ⟨x,hx⟩

/-- An ordered field is real closed if it satisfies the positive-square axiom
and the root axiom for each odd degree. -/
theorem isRealClosed_of_scheme_validity
    (hSquare : ∀ ρ : ℕ → K,Holds constants positiveSquare ρ)
    (hOdd : ∀ n : ℕ,∀ ρ : ℕ → K,Holds constants (oddSentence n) ρ) : IsRealClosed K :=
  IsRealClosed.of_linearOrderedField
    (fun hx => isSquare_of_nonneg_of_positiveSquare constants hSquare hx)
    (fun hf => odd_root_of_oddSentences constants hOdd _ hf)

/-- An ordered field satisfies `A` if each word in `A` codes a formula
true under every assignment in the field. -/
def ModelsWords (A : Set ℕ) : Prop := ∀ word∈A,
  ∃ φ : Formula,formulaCode φ=word ∧ ∀ ρ : ℕ → K,Holds constants φ ρ

omit [IsStrictOrderedRing K] in
theorem formula_valid_of_models {A : Set ℕ} (h : ModelsWords constants A)
    (φ : Formula) (hφ : formulaCode φ∈A) : ∀ ρ : ℕ → K,Holds constants φ ρ := by
  obtain ⟨ψ,hcode,hvalid⟩ := h (formulaCode φ) hφ
  have he : ψ=φ := NamedPostfixEncoding.formulaCode_injective hcode
  exact he ▸ hvalid

/-- Every ordered field satisfying the recursive axiom set is real closed. -/
theorem isRealClosed_of_models (h : ModelsWords constants RCFAxiomWords) : IsRealClosed K :=
  isRealClosed_of_scheme_validity constants
    (formula_valid_of_models constants h positiveSquare positiveSquare_mem)
    (fun n => formula_valid_of_models constants h (oddSentence n) (oddSentence_mem n))

/-- An ordered field satisfies the recursive axiom set if and only if it is
real closed, for any interpretation of the constants `cₙ`. -/
theorem modelsRCF_iff_isRealClosed : ModelsWords constants RCFAxiomWords ↔ IsRealClosed K := by
  constructor
  · exact isRealClosed_of_models constants
  · intro h
    let : IsRealClosed K := h
    intro word hw
    exact Semantics.rcf_words_valid constants word hw

theorem formula_axioms_iff_isRealClosed :
    (∀ φ : Formula,formulaCode φ∈RCFAxiomWords → ∀ ρ : ℕ → K,Holds constants φ ρ) ↔ IsRealClosed K := by
  constructor
  · intro h
    exact isRealClosed_of_scheme_validity constants
      (h positiveSquare positiveSquare_mem) (fun n => h (oddSentence n) (oddSentence_mem n))
  · intro h φ hφ
    exact formula_valid_of_models constants ((modelsRCF_iff_isRealClosed constants).mpr h) φ hφ

/-- The T_a adds precisely its original strict cut sentences to that real-closed-field
axiom set. This concerns T_a, not arbitrary Γ. -/
theorem modelsTheory_iff (a : Point) : ModelsWords constants (theoryAxioms a) ↔
    IsRealClosed K ∧ ModelsWords constants (cutAxioms a) := by
  constructor
  · intro h
    exact ⟨(modelsRCF_iff_isRealClosed constants).mp (fun word hw => h word (Or.inl hw)),
      fun word hw => h word (Or.inr hw)⟩
  · rintro ⟨hrcf,hcut⟩ word (hword | hword)
    · exact ((modelsRCF_iff_isRealClosed constants).mpr hrcf) word hword
    · exact hcut word hword

end CategoricalEssentialIncompleteness.V46.Miller.RealClosedAxioms.Characterization
