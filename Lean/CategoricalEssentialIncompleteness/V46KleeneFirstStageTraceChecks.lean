/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneRawDeductionOutputs
public import CategoricalEssentialIncompleteness.V46KleeneFirstStageTrace

/-! # Equational deductions and first successful stages -/

@[expose] public section

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoricalEssentialIncompleteness.V46
open CategoricalEssentialIncompleteness.V46.KleeneEquational

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational

example (x a b y : ℕ) (hy : y = a ∨ y = b) :
    successfulDeduction (twoFactSystem x a b) x (singletonFact x y) :=
  twoFactSystem_deduction x a b y hy

example : ∃ e x q r : ℕ,
    successfulDeduction e x q ∧ successfulDeduction e x r ∧ rawOutput q ≠ rawOutput r :=
  exists_distinct_deduction_outputs

#print axioms twoFactSystem
#print axioms twoFactSystem_deduction
#print axioms exists_distinct_deduction_outputs

end CategoricalEssentialIncompleteness.V46.KleeneEquational

end

section

open scoped Classical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
open CategoricalEssentialIncompleteness.V46
open CategoricalEssentialIncompleteness.V46.KleeneEquational
open CategoricalEssentialIncompleteness.V46.KleeneEquational.Arithmetization

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.FirstStage

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (e x q : M) : (least.val.Evalb ![e,x,q] ∧
    ∀ r < q, ¬ least.val.Evalb ![e,x,r]) ↔ least.val.Evalb ![e,x,q] :=
  least_passing_iff e x q

example (e x h : M) : ∃! o : M, stage.val.Evalb ![e,x,h,o] :=
  stage_existsUnique e x h

example (e x h y : M) : traceAtStage.val.Evalb ![e,x,h,y] ↔
    least.val.Evalb ![e,x,h] ∧ output.val.Evalb ![h,y] :=
  trace_iff e x h y

example (P : 𝚺₁.Semisentence 3) (hP : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence P) :
    𝗣𝗔 ⊢ traceSentence P :=
  paired_graph_PA P hP

example : 𝗣𝗔 ⊢ traceSentence CertificateParameters.nativePair :=
  paired_history_trace_PA

example : Primrec numericalStage :=
  numericalStage_primrec

example (e x h o : ℕ) :
    stage.val.Evalb ![e,x,h,o] ↔ o = numericalStage (e,x,h) :=
  numericalStage_iff e x h o

#print axioms leastPi
#print axioms stage
#print axioms traceAtStage
#print axioms traceCode
#print axioms traceSentence
#print axioms leastPi_iff
#print axioms least_passing_iff
#print axioms stage_iff
#print axioms stage_existsUnique
#print axioms trace_iff
#print axioms traceCode_eval
#print axioms paired_graph_PA
#print axioms paired_history_trace_PA
#print axioms numericalStage
#print axioms numericalStage_primrec
#print axioms numericalStage_iff

end CategoricalEssentialIncompleteness.V46.KleeneEquational.FirstStage

end
