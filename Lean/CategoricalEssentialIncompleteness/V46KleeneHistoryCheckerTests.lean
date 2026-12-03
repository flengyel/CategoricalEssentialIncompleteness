/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneHistoryChecker

/-! # Typed applications of the bounded history test -/

@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.BoundedArithmetic
open PrimeCoordinates

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example {n : ℕ} (d : Program (n+1)) (v : Fin n → M) : run (scan d) (0 :> v)=1 := by
  simp [run_scan,bit]

example (u v : M) : run isLess ![u,v]=1 ↔ u<v := by simp

example {n : ℕ} (B : 𝚺₀.Semisentence n) :
    ∃ d : Program n, ∀ (N : Type) [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]
      (v : Fin n → N), run d v=bit (B.val.Evalb v) := formula_program B.sigma_prop

example (e x y w : M) : run checker ![e,x,y,w]=1 ↔
    BoundedHistoryCertificates.matrix.val.Evalb ![w,e,x,y] := by simp [checker_eval]

example : RightWitness.positiveChecker (HistoryChecker.baseProgram:M)
    (RightWitness.standard 0 1 HistoryChecker.rootLetter) := HistoryChecker.positive

#print axioms run_subFrom
#print axioms run_isEqual
#print axioms run_scan
#print axioms formula_program
#print axioms checker_eval
#print axioms checker_nat
#print axioms HistoryChecker.baseProgram_isSystem
#print axioms HistoryChecker.positive
#print axioms HistoryChecker.translation_primrec
#print axioms HistoryChecker.translation_numeral

end CategoricalEssentialIncompleteness.V46.KleeneEquational.BoundedArithmetic
