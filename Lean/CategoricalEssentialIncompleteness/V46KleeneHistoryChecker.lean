/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedFormulaProgram
public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveGroundProof
public import CategoricalEssentialIncompleteness.V46KleeneReverseAdapterIndexPA

/-! # Ground deductions of the fixed history checker

The three letters below the starting offset are available for the chief
function, the positive guard and the unary program. The checker retains the
function letter of the root of its definition tree.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.HistoryChecker
open BoundedArithmetic PrimitiveRecursiveEquations PrimeCoordinates PrimeCoordinates.RightWitness
open PrimeCoordinates.GroundEquations

abbrev rootLetter : ℕ := 3+Encodable.encode ([] : List ℕ)
def baseProgram : ℕ := program checker.2 3 []
def translate : ℕ → ℕ := adapterIndex baseProgram 0 1 rootLetter 2
def translationGraph : 𝚺₁.Semisentence 2 := adapterIndexGraph baseProgram 0 1 rootLetter 2

theorem baseProgram_isSystem : isSystem baseProgram := program_isSystem _ _ _
theorem translation_primrec : Primrec translate := adapterIndex_primrec _ _ _ _ _
theorem translation_numeral (i : ℕ) : translationGraph.val.Evalb ![translate i,i] :=
  (adapterIndexGraph_nat _ _ _ _ _ _ _).mpr rfl

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem checker_value (e x y w : M) :
    WitnessGuard.checkGraph.val.Evalb ![run checker ![e,x,y,w],e,x,y,w] := by
  rw [checker_eval]
  by_cases h : BoundedHistoryCertificates.matrix.val.Evalb ![w,e,x,y] <;>
    simp [WitnessGuard.checkFormula,Matrix.comp_vecCons'',bit,h]

theorem positive : positiveChecker (baseProgram:M) (standard 0 1 rootLetter) := by
  intro i x y w hw
  have hc : value checker.2 (List.ofFn ![i,x,y,w])=(1:M) := by
    change run checker ![i,x,y,w]=1
    simpa [checker_eval] using hw
  have hp := program_deduces checker.2 3 [] (![i,x,y,w] : Fin 4 → M)
  rw [hc] at hp
  simpa [baseProgram,Derivable,numericalApplication,RightWitness.checkCall,standard,
    functionAt,rootLetter,List.ofFn_succ] using hp

end CategoricalEssentialIncompleteness.V46.KleeneEquational.HistoryChecker
