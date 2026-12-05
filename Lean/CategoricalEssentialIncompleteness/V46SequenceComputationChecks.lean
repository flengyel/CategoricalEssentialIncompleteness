/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneLeastDeduction
public import CategoricalEssentialIncompleteness.V46KleeneSystemCodes
public import CategoricalEssentialIncompleteness.V46SequenceComputationLaws

/-! # Types of the computation-sequence and program-numbering comparisons -/

public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open Nat.ArithPart₁ CategoricalRiceShapiro.ArithmeticCode CategoricalRiceShapiro.Evaluator
open FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46
open EvaluatorComputationSequences

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (e x v y i : M) (h : computationSequence.val.Evalb ![e,x,v,y]) (hi : i+1 < len v) :
    Semiformula.Evalb (nth v i :> ![i,UniformTrace.ModelHistory.history i])
      (code (codeEvaluatorRow (Code.proj (1 : Fin 2)))) := recorded_row e x v y i h hi

example (e x q : M) (h : SequenceComputationNumbering.computation.val.Evalb ![e,x,q]) :
    SequenceComputationNumbering.readOutput q = lastItem (SequenceComputationNumbering.sequence q) :=
  SequenceComputationNumbering.accepted_last_item e x q h

example (e x v y : M) (h : computationSequence.val.Evalb ![e,x,v,y]) :
    ∃ q : M, SequenceComputationNumbering.computation.val.Evalb ![e,x,q] ∧
      SequenceComputationNumbering.sequence q = v ∧ SequenceComputationNumbering.readOutput q = y :=
  SequenceComputationNumbering.encode_sequence e x v y h

example (e x y : M) : SequenceComputationNumbering.graph.val.Evalb ![e,x,y] ↔
    UniformTrace.graph.val.Evalb ![e,x,y] := SequenceComputationNumbering.graph_eval e x y

example (K : 𝚺₀.Semisentence 3) (e x t : M) :
    (KleeneComputation.least (KleeneComputation.shiftComputation K)).val.Evalb ![e,x,t] ↔
      ∃ q : M, t = q+1 ∧ (KleeneComputation.least K).val.Evalb ![e,x,q] :=
  KleeneComputation.shift_least K e x t
end Models

example : 𝗣𝗔 ⊢ SequenceComputationNumbering.evaluationLaws := SequenceComputationNumbering.evaluation_PA
example (e : ℕ) : 𝗣𝗔 ⊢ SequenceComputationNumbering.sectionLaws e := SequenceComputationNumbering.section_PA e
example (B : 𝚺₁.Semisentence 3) (h : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence B) :
    ∃ i : ℕ, 𝗣𝗔 ⊢ KleeneComputation.recursionSentence SequenceComputationNumbering.graph B i :=
  SequenceComputationNumbering.recursion_PA B h
example (R : List ℕ → ℕ → ℕ → Prop) :
    ¬ ∀ e x y : ℕ, KleeneSystemCodes.systemGraph R e x y ↔ UniformTrace.graph.val.Evalb ![e,x,y] :=
  KleeneSystemCodes.index_comparison_fails R

#print axioms EvaluatorComputationSequences.sequence_graph_PA
#print axioms EvaluatorComputationSequences.recorded_row
#print axioms SequenceComputationNumbering.accepted_last_item
#print axioms SequenceComputationNumbering.encode_sequence
#print axioms SequenceComputationNumbering.graph_PA
#print axioms SequenceComputationNumbering.computation_primrec
#print axioms SequenceComputationNumbering.output_primrec
#print axioms SequenceComputationNumbering.last_output_PA
#print axioms SequenceComputationNumbering.evaluation_PA
#print axioms SequenceComputationNumbering.section_PA
#print axioms SequenceComputationNumbering.recursion_PA
#print axioms SequenceComputationNumbering.traceCode_PA
#print axioms KleeneComputation.leastDeduction_PA
#print axioms KleeneComputation.shift_PA
#print axioms KleeneSystemCodes.primeTupleFrom_positive
#print axioms KleeneSystemCodes.index_comparison_fails
end CategoricalEssentialIncompleteness.V46
