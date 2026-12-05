/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticInternalComparison
public import CategoricalEssentialIncompleteness.V46KleeneNumberingComparison

/-! # Numeral proofs for the chosen diagonal program of Section 8

The unary formulas use the program graph and the standard diagonal index
chosen in the manuscript. Their syntax determines the substituted words.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
open CategoricalEssentialIncompleteness.LocalConnectedness

namespace CategoricalEssentialIncompleteness.V46.KleeneComputation.DiagonalProofBounds

open SyntacticPredicates NamedArithmeticSignature

variable (G : 𝚺₁.Semisentence 3) (d : ℕ)

def alpha : 𝚺₁.Semisentence 1 := .mkSigma “x. ∃ m, !G.val !!(d) x (2 * m)”

def beta : 𝚺₁.Semisentence 1 := .mkSigma “x. ∃ m, !G.val !!(d) x (2 * m + 1)”

abbrev namedAlpha : Formula := NamedArithmeticUnarySubstitution.namedFormula (alpha G d).val

abbrev instanceFormula (n : ℕ) : Formula :=
  NamedArithmeticDiagonalBounds.instanceFormula (alpha G d).val n

def theta (n : ℕ) : ℕ := NamedArithmeticFixedSubstitution.value (namedAlpha G d) n

theorem theta_primrec : Primrec (theta G d) :=
  NamedArithmeticFixedSubstitution.value_primrec (namedAlpha G d)

theorem instance_word (n : ℕ) :
    theta G d n = formulaCode (instanceFormula G d n) ∧ (instanceFormula G d n).freeVariables = [] :=
  NamedArithmeticDiagonalBounds.standard_instance_result (alpha G d).val n

theorem free_variables : ∀ y, y ∈ (namedAlpha G d).freeVariables → y = 0 :=
  NamedArithmeticUnarySubstitution.namedFormula_freeVariables (alpha G d).val

def diagonalSentence : ArithmeticSentence := “∀ x y, !G.val !!(d) x y ↔ !G.val x x y”

def diagonalGraph : Graph := .mkSigma “x y. !G.val x x y”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem diagonal_eval (hd : 𝗣𝗔 ⊢ diagonalSentence G d) (x y : M) :
    G.val.Evalb ![(d : M), x, y] ↔ G.val.Evalb ![x, x, y] := by
  have h := consequence_iff.mp (Theory.Proof.sound hd) M inferInstance
  have h' : ∀ x y : M, G.val.Evalb ![(d : M), x, y] ↔ G.val.Evalb ![x, x, y] := by
    simpa [models_iff, diagonalSentence, numeral_eq_natCast_app] using h
  exact h' x y

@[simp] theorem alpha_eval (x : M) : (alpha G d).val.Evalb ![x] ↔
    ∃ m : M, G.val.Evalb ![(d : M), x, 2 * m] := by
  simp [alpha, numeral_eq_natCast_app]

@[simp] theorem beta_eval (x : M) : (beta G d).val.Evalb ![x] ↔
    ∃ m : M, G.val.Evalb ![(d : M), x, 2 * m + 1] := by
  simp [beta, numeral_eq_natCast_app]

theorem output_disjoint (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G) (x : M) :
    ¬ ((alpha G d).val.Evalb ![x] ∧ (beta G d).val.Evalb ![x]) := by
  let : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  let : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := models_of_subtheory (U := 𝗜𝚺₁) inferInstance
  have h := consequence_iff.mp (Theory.Proof.sound hf) M inferInstance
  have unique : ∀ i x y z : M, G.val.Evalb ![i, x, y] → G.val.Evalb ![i, x, z] → y = z := by
    simpa [models_iff, KleeneComputation.functionalFamilySentence] using h
  rintro ⟨ha, hb⟩
  obtain ⟨a, ha⟩ := (alpha_eval G d x).mp ha
  obtain ⟨b, hb⟩ := (beta_eval G d x).mp hb
  have he := unique (d : M) x _ _ ha hb
  have hm := congrArg (fun v : M => v % 2) he
  simp at hm

end Models

theorem least_computation_functional (K : 𝚺₀.Semisentence 3) (U : Graph)
    (hu : 𝗣𝗔 ⊢ functionalSentence U) :
    𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence (KleeneComputation.graph K U) := by
  apply complete.{0} 𝗣𝗔
  intro M _ hM
  have hU := consequence_iff.mp (Theory.Proof.sound hu) M hM
  rw [models_iff, functionalSentence_eval] at hU
  have unique (i x y z : M) (hy : (KleeneComputation.graph K U).val.Evalb ![i, x, y])
      (hz : (KleeneComputation.graph K U).val.Evalb ![i, x, z]) : y = z := by
    simp only [KleeneComputation.graph_eval, KleeneComputation.trace_eval] at hy hz
    obtain ⟨q, hq, hy⟩ := hy
    obtain ⟨r, hr, hz⟩ := hz
    obtain rfl := KleeneComputation.least_unique K i x q r hq hr
    exact hU q y z hy hz
  simpa [models_iff, KleeneComputation.functionalFamilySentence] using unique

theorem diagonalGraph_functional (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G) :
    𝗣𝗔 ⊢ functionalSentence (diagonalGraph G) := by
  apply complete.{0} 𝗣𝗔
  intro M _ hM
  have h := consequence_iff.mp (Theory.Proof.sound hf) M hM
  have unique : ∀ i x y z : M, G.val.Evalb ![i, x, y] → G.val.Evalb ![i, x, z] → y = z := by
    simpa [models_iff, KleeneComputation.functionalFamilySentence] using h
  have hdiag (x y z : M) := unique x x y z
  simpa [models_iff, functionalSentence, diagonalGraph] using hdiag

theorem diagonal_exists_of_recursion (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G)
    (fixed : ∀ B : 𝚺₁.Semisentence 3, 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence B →
      ∃ i : ℕ, 𝗣𝗔 ⊢ KleeneComputation.recursionSentence G B i) :
    ∃ d : ℕ, 𝗣𝗔 ⊢ diagonalSentence G d := by
  obtain ⟨i, hi⟩ := KleeneComputation.realization_of_recursion G fixed
    (diagonalGraph G) (diagonalGraph_functional G hf)
  refine ⟨i, ?_⟩
  apply complete.{0} 𝗣𝗔
  intro M _ hM
  have h := consequence_iff.mp (Theory.Proof.sound hi) M hM
  simpa [models_iff, uniformSentence, KleeneComputation.programSection, diagonalGraph, diagonalSentence] using h

def disjointSentence : ArithmeticSentence := ∀¹ (∼((alpha G d).val ⋏ (beta G d).val))

theorem disjoint_PA (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G) :
    𝗣𝗔 ⊢ disjointSentence G d := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa only [models_iff, disjointSentence, Semiformula.eval_all, LogicalConnective.HomClass.map_neg,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.neg_eq, LogicalConnective.Prop.and_eq]
      using output_disjoint G d hf (M := M)

theorem numeral_PA (F : 𝚺₁.Semisentence 1) (n : ℕ) (h : F.val.Evalb (M := ℕ) ![n]) :
    𝗣𝗔 ⊢ (F.val/[(↑n : ArithmeticSemiterm Empty 0)] : ArithmeticSentence) := by
  let : 𝗥₀ ⪯ 𝗣𝗔 := WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply sigma_one_completeness (by simp)
  simpa [models_iff] using h

theorem beta_refutes_alpha_PA (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G)
    (n : ℕ) (h : (beta G d).val.Evalb ![n]) :
    𝗣𝗔 ⊢ ∼((alpha G d).val/[(↑n : ArithmeticSemiterm Empty 0)] : ArithmeticSentence) := by
  have hb := numeral_PA (beta G d) n h
  apply complete.{0} 𝗣𝗔
  intro M _ hM
  have hbM := consequence_iff.mp (Theory.Proof.sound hb) M hM
  rw [ClassicalPrograms.numeralInstance_eval] at hbM
  rw [Semantics.Not.models_not, ClassicalPrograms.numeralInstance_eval]
  exact fun ha => output_disjoint G d hf _ ⟨ha, hbM⟩

theorem positive_derivation (A : Carrier) (hA : ArithmeticNamedAxiomComparison.ExtendsPA A)
    (n : ℕ) (ha : (alpha G d).val.Evalb ![n]) :
    SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound A (instanceFormula G d n) :=
  ArithmeticNamedProofTranslation.expanded_instance_proof A
    (ArithmeticNamedAxiomComparison.axiomsAdmissible_PA A hA) (alpha G d).val n
    (numeral_PA (alpha G d) n ha)

theorem negative_derivation (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G)
    (A : Carrier) (hA : ArithmeticNamedAxiomComparison.ExtendsPA A)
    (n : ℕ) (hb : (beta G d).val.Evalb ![n]) :
    SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound A (.neg (instanceFormula G d n)) :=
  ArithmeticNamedProofTranslation.expanded_instance_refutation A
    (ArithmeticNamedAxiomComparison.axiomsAdmissible_PA A hA) (alpha G d).val n
    (beta_refutes_alpha_PA G d hf n hb)

theorem alpha_of_even_self_standard
    (hd : ∀ x y : ℕ, G.val.Evalb ![d, x, y] ↔ G.val.Evalb ![x, x, y]) (n m : ℕ)
    (h : G.val.Evalb ![n, n, 2 * m]) : (alpha G d).val.Evalb ![n] :=
  (alpha_eval G d n).mpr ⟨m, by simpa only [natCast_nat] using (hd n (2 * m)).mpr h⟩

theorem beta_of_odd_self_standard
    (hd : ∀ x y : ℕ, G.val.Evalb ![d, x, y] ↔ G.val.Evalb ![x, x, y]) (n m : ℕ)
    (h : G.val.Evalb ![n, n, 2 * m + 1]) : (beta G d).val.Evalb ![n] :=
  (beta_eval G d n).mpr ⟨m, by simpa only [natCast_nat] using (hd n (2 * m + 1)).mpr h⟩

def signedBounds (A : Carrier) : ArithmeticSentence :=
  let F := alpha G d
  let H := beta G d
  let C := NamedArithmeticProofSearch.positive A (namedAlpha G d)
  let N := NamedArithmeticProofSearch.negative A (namedAlpha G d)
  “(∀ x, !F.val x → !C.val x) ∧ (∀ x, !H.val x → !N.val x)”

theorem standard_bounds (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G)
    (A : Carrier) (hA : ArithmeticNamedAxiomComparison.ExtendsPA A) :
    ℕ↓[ℒₒᵣ] ⊧ signedBounds G d A := by
  have hp (n : ℕ) (h : (alpha G d).val.Evalb ![n]) :
      (NamedArithmeticProofSearch.positive A (namedAlpha G d)).val.Evalb ![n] :=
    ArithmeticInternalComparison.native_instance_positive A (alpha G d).val n
      (positive_derivation G d A hA n h)
  have hn (n : ℕ) (h : (beta G d).val.Evalb ![n]) :
      (NamedArithmeticProofSearch.negative A (namedAlpha G d)).val.Evalb ![n] :=
    ArithmeticInternalComparison.native_instance_negative A (alpha G d).val n
      (negative_derivation G d hf A hA n h)
  simpa [models_iff, signedBounds] using And.intro hp hn

theorem elementary_bounds (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G)
    (A : Carrier) (hA : ArithmeticNamedAxiomComparison.ExtendsPA A)
    (M : Type) [ORingStructure M] [M ≡ₑ[ℒₒᵣ] ℕ] : M↓[ℒₒᵣ] ⊧ signedBounds G d A :=
  Tarski.Structure.ElementaryEquiv.models.mpr (standard_bounds G d hf A hA)

end CategoricalEssentialIncompleteness.V46.KleeneComputation.DiagonalProofBounds
