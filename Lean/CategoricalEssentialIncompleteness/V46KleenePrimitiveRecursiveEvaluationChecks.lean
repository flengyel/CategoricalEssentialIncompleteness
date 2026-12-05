/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveEvaluation

/-! # Applications of the finite equation compiler at its arithmetic types -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoricalEssentialIncompleteness.V46.KleeneEquational
open Arithmetic PrimeCoordinates PrimeCoordinates.FunctionTerms PrimeCoordinates.GroundEquations
open PrimeCoordinates.DeductionSoundness FiniteSignature PrimitiveRecursiveEquations
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Primrec f) : Nonempty (Definition f) :=
  exists_definition_of_primrec hf

example {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) (xs : List.Vector ℕ n) :
    value d xs.toList=f xs := value_nat d xs

example {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) (o : ℕ) (p : List ℕ)
    (xs : Fin n → M) (y : M) :
    (∃ w : M, derives (program d o p:M) w ∧ coordinate 0 w=
      equationNumber (numericalApplication (functionAt o p:M) (List.ofFn xs)) (numeralValue y)) ↔
        y=value d (List.ofFn xs) := program_deduces_iff d o p xs y

example {f : List.Vector ℕ 4 → ℕ} (d : Definition f) (o : ℕ) (p : List ℕ)
    {S : List (Meaning M)} (h : Selects S d o p) (a : M → M) :
    dispatch S (functionAt o p:M) 5 a=value d [a 1,a 2,a 3,a 4] := by
  have hrow := root_dispatch h a
  norm_num [List.ofFn_succ] at hrow
  exact hrow

example {n : ℕ} {f : List.Vector ℕ n → ℕ} {d : Definition f} {o : ℕ} {p : List ℕ}
    {S : List (Meaning M)} (h : Selects S d o p) {e : M} (hm : memberAt (program d o p:M) e) :
    satisfies (interpretation S) e := rows_satisfied h hm

example {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) (o : ℕ) (p : List ℕ) :
    𝗣𝗔 ⊢ groundEvaluationSentence d o p := groundEvaluation_PA d o p

#print axioms exists_definition_of_primrec
#print axioms program_isSystem
#print axioms value_nat
#print axioms program_deduces
#print axioms symbolAt_injective
#print axioms child_symbols_disjoint
#print axioms symbolAt_fresh
#print axioms helpers_selects
#print axioms root_dispatch
#print axioms rows_satisfied
#print axioms helper_rows_satisfied
#print axioms program_deduces_iff
#print axioms groundEvaluation_PA
