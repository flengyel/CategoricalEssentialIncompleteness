/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneDeductionCompilerPA

/-! # The first stage and two history programs for the literal deduction rules -/

@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (e x h y : M) : firstStage.val.Evalb ![e,x,h,y] ↔
    firstAccepted e x h ∧ Arithmetic.rawOutputGraph.val.Evalb ![h,y] := firstStage_eval e x h y

example (e x h o : ℕ) :
    stageGraph.val.Evalb ![e,x,h,o] ↔ o=FirstStage.numericalStage (e,x,h) := stageGraph_nat e x h o

example (P : 𝚺₁.Semisentence 3) (h : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence P) :
    𝗣𝗔 ⊢ stageSentence stageGraph P (pairedTrace P) computationGraph := stage_PA P h

example : 𝗣𝗔 ⊢ compilationSentence (historyIndexGraph computationGraph) computationGraph := output_compilation_PA
example : 𝗣𝗔 ⊢ compilationSentence (historyIndexGraph deductionTrace) deductionTrace := trace_compilation_PA

example (e x h y : M) : UniformTrace.graph.val.Evalb ![historyIndex deductionTrace e,x,⟪h,y⟫] ↔
    firstAccepted e x h ∧ Arithmetic.rawOutputGraph.val.Evalb ![h,y] := history_outputs_first_deduction e x h y

example : Primrec (historyIndex computationGraph (M:=ℕ)) := historyIndex_primrec _
example : Primrec (historyIndex deductionTrace (M:=ℕ)) := historyIndex_primrec _

#print axioms stageGraph_unique
#print axioms firstStage_eval
#print axioms stageGraph_nat
#print axioms stage_PA
#print axioms output_compilation_PA
#print axioms trace_compilation_PA
#print axioms historyIndex_primrec
#print axioms history_outputs_first_deduction

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
