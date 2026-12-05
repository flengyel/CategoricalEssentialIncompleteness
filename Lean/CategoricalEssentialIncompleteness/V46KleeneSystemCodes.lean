/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46UniformTrace
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Prime.Nth

/-! # The program index zero in two enumerations

Kleene's *Introduction to Metamathematics*, §§52 and 56, represents a system
of equations by the prime-power tuple of its equations. Every such code is
positive. In the history evaluator the program with index zero computes zero.
Any comparison with the book's enumeration must take account of this difference.
-/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ConcreteEvaluator

namespace CategoricalEssentialIncompleteness.V46.KleeneSystemCodes

/-- Kleene numbers the first prime by zero and uses the entities' Gödel
numbers as exponents without an offset (§52). -/
def primeTupleFrom (i : ℕ) : List ℕ → ℕ
  | [] => 1
  | a :: as => (Nat.nth Nat.Prime i) ^ a * primeTupleFrom (i + 1) as

theorem primeTupleFrom_positive (i : ℕ) (entries : List ℕ) :
    0 < primeTupleFrom i entries := by
  induction entries generalizing i with
  | nil => exact Nat.zero_lt_one
  | cons a rest ih =>
    have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    exact Nat.mul_pos (Nat.pow_pos hp.pos) (ih (i + 1))

/-- Section 56, Df6, forms a system from a nonempty tuple of equations.
The implication below also applies when arity or well-formedness
conditions further restrict the systems. -/
def systemGraph (evaluates : List ℕ → ℕ → ℕ → Prop) (e x y : ℕ) : Prop :=
  ∃ equations : List ℕ, equations ≠ [] ∧ e = primeTupleFrom 0 equations ∧ evaluates equations x y

theorem zero_no_system (evaluates : List ℕ → ℕ → ℕ → Prop) (x y : ℕ) :
    ¬ systemGraph evaluates 0 x y := by
  rintro ⟨equations, _, he, _⟩
  exact (Nat.ne_of_gt (primeTupleFrom_positive 0 equations)) he.symm

theorem history_zero (x : ℕ) : UniformTrace.graph.val.Evalb ![0,x,0] := by
  have hg := canonicalPartrecGraphFormula_eval_iff_eventualGraph (M := ℕ) 0 x 0
  simp only [ORingStructure.numeral] at hg
  apply hg.mpr
  apply (eventualGraph_adequate 0 x 0).mpr
  simp only [Kleene.eval, Nat.Partrec.Code.ofNatCode_eq, Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.eval]
  exact Part.mem_some_iff.mpr rfl

theorem index_comparison_fails (evaluates : List ℕ → ℕ → ℕ → Prop) :
    ¬ ∀ e x y : ℕ, systemGraph evaluates e x y ↔ UniformTrace.graph.val.Evalb ![e,x,y] := by
  intro h
  exact zero_no_system evaluates 0 0 ((h 0 0 0).mpr (history_zero 0))

end CategoricalEssentialIncompleteness.V46.KleeneSystemCodes
