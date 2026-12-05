/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46EvaluatorComputationSequences
public import CategoricalEssentialIncompleteness.V46CertificateStages

/-! # A bounded numbering of evaluator computations

A computation code records its program, input, sequence of evaluator rows,
final output, and a witness to the bounded matrix that verifies these data.
The output occurs at the last position in the sequence. A second copy in the
code gives a bounded definition of its reader. Invalid codes return zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch

namespace CategoricalEssentialIncompleteness.V46.SequenceComputationNumbering
open EvaluatorComputationSequences
open scoped Classical

def sequenceData : 𝚺₁.Semisentence 1 := .mkSigma
  “d. ∃ p r e x v y, !pairDef.val d p r ∧ !pairDef.val p e x ∧
    !pairDef.val r v y ∧ !computationSequence.val e x v y”

def valid : 𝚺₀.Semisentence 1 := let B := FiniteSigmaOne.witnessMatrix sequenceData
  .mkSigma “q. ∃ d < q + 1, ∃ w < q + 1, !pairDef.val q d w ∧ !B.val w d”

def computation : 𝚺₀.Semisentence 3 := .mkSigma
  “e x q. !valid.val q ∧ ∃ d < q + 1, !pi₁Def.val d q ∧
    ∃ p < d + 1, !pi₁Def.val p d ∧ !pairDef.val p e x”

def output : 𝚺₀.Semisentence 2 := .mkSigma
  “q y. (!valid.val q ∧ ∃ d < q + 1, !pi₁Def.val d q ∧
    ∃ r < d + 1, !pi₂Def.val r d ∧ !pi₂Def.val y r) ∨ (¬!valid.val q ∧ y = 0)”

def outputGraph : Graph := .mkSigma output.val output.sigma_prop.of_zero

abbrev graph : 𝚺₁.Semisentence 3 := KleeneComputation.graph computation outputGraph

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def sequence (q : M) : M := π₁ (π₂ (π₁ q))

def recordedOutput (q : M) : M := π₂ (π₂ (π₁ q))

theorem sequenceData_eval (d : M) : sequenceData.val.Evalb ![d] ↔
    computationSequence.val.Evalb ![π₁ (π₁ d),π₂ (π₁ d),π₁ (π₂ d),π₂ (π₂ d)] := by
  have h : sequenceData.val.Evalb ![d] ↔ ∃ p r e x v y : M,
      d = ⟪p,r⟫ ∧ p = ⟪e,x⟫ ∧ r = ⟪v,y⟫ ∧ computationSequence.val.Evalb ![e,x,v,y] := by
    simp [sequenceData]
  rw [h]
  constructor
  · rintro ⟨p,r,e,x,v,y,rfl,rfl,rfl,hv⟩
    simpa only [pi₁_pair, pi₂_pair] using hv
  · exact fun hv => ⟨π₁ d, π₂ d, _, _, _, _, (pair_unpair _).symm,
      (pair_unpair _).symm, (pair_unpair _).symm, hv⟩

theorem valid_eval (q : M) : valid.val.Evalb ![q] ↔
    (FiniteSigmaOne.witnessMatrix sequenceData).val.Evalb ![π₂ q,π₁ q] := by
  have h : valid.val.Evalb ![q] ↔ ∃ d ≤ q, ∃ w ≤ q, q = ⟪d,w⟫ ∧
      (FiniteSigmaOne.witnessMatrix sequenceData).val.Evalb ![w,d] := by
    simp [valid, Arithmetic.lt_succ_iff_le]
  rw [h]
  constructor
  · rintro ⟨d,_,w,_,rfl,hw⟩
    simpa only [pi₁_pair, pi₂_pair] using hw
  · exact fun hw => ⟨π₁ q, pi₁_le_self _, π₂ q, pi₂_le_self _, (pair_unpair _).symm, hw⟩

theorem computation_eval (e x q : M) : computation.val.Evalb ![e,x,q] ↔
    valid.val.Evalb ![q] ∧ π₁ (π₁ q) = ⟪e,x⟫ := by
  simp [computation, Arithmetic.lt_succ_iff_le, pi₁_le_self]
  exact fun _ => ⟨fun h => h.2.symm, fun h => ⟨h ▸ pi₁_le_self _, h.symm⟩⟩

private theorem verified_sequence (q : M) (hq : valid.val.Evalb ![q]) :
    computationSequence.val.Evalb
      ![π₁ (π₁ (π₁ q)),π₂ (π₁ (π₁ q)),sequence q,recordedOutput q] :=
  (sequenceData_eval _).mp ((FiniteSigmaOne.witnessMatrix_eval sequenceData _).mpr
    ⟨π₂ q, (valid_eval q).mp hq⟩)

def readOutput (q : M) : M := by
  classical
  exact if valid.val.Evalb ![q] then lastItem (sequence q) else 0

theorem readOutput_formula (q : M) :
    readOutput q = if valid.val.Evalb ![q] then recordedOutput q else 0 := by
  classical
  by_cases hv : valid.val.Evalb ![q]
  · simp [readOutput, hv, final_item _ _ _ _ (verified_sequence q hv)]
  · simp [readOutput, hv]

theorem output_eval (q y : M) : outputGraph.val.Evalb ![q,y] ↔ y = readOutput q := by
  classical
  rw [readOutput_formula]
  by_cases hv : valid.val.Evalb ![q] <;>
    simp [outputGraph, output, recordedOutput, hv, Arithmetic.lt_succ_iff_le, pi₁_le_self, pi₂_le_self]

theorem readOutput_invalid (q : M) (hq : ¬ valid.val.Evalb ![q]) : readOutput q = 0 := by
  simp [readOutput, hq]

theorem readOutput_le (q : M) : readOutput q ≤ q := by
  classical
  by_cases hv : valid.val.Evalb ![q]
  · simpa [readOutput_formula, hv, recordedOutput] using
      le_trans (pi₂_le_self (π₂ (π₁ q))) (le_trans (pi₂_le_self _) (pi₁_le_self q))
  · simp [readOutput_invalid q hv]

theorem accepted_sequence (e x q : M) (hq : computation.val.Evalb ![e,x,q]) :
    computationSequence.val.Evalb ![e,x,sequence q,readOutput q] := by
  classical
  obtain ⟨hv,hp⟩ := (computation_eval e x q).mp hq
  rw [readOutput_formula, ite_eq_left hv]
  have h := verified_sequence q hv
  rw [hp, pi₁_pair, pi₂_pair] at h
  exact h

theorem accepted_last_item (e x q : M) (hq : computation.val.Evalb ![e,x,q]) :
    readOutput q = lastItem (sequence q) :=
  (final_item e x _ _ (accepted_sequence e x q hq)).symm

theorem encode_sequence (e x v y : M) (hv : computationSequence.val.Evalb ![e,x,v,y]) :
    ∃ q : M, computation.val.Evalb ![e,x,q] ∧ sequence q = v ∧ readOutput q = y := by
  classical
  let d := ⟪⟪e,x⟫,⟪v,y⟫⟫
  have hd : sequenceData.val.Evalb ![d] :=
    (sequenceData_eval _).mpr (by simpa only [d,pi₁_pair,pi₂_pair] using hv)
  obtain ⟨w,hw⟩ := (FiniteSigmaOne.witnessMatrix_eval sequenceData d).mp hd
  let q := ⟪d,w⟫
  have hvalid : valid.val.Evalb ![q] :=
    (valid_eval _).mpr (by simpa only [q,pi₁_pair,pi₂_pair] using hw)
  refine ⟨q, (computation_eval _ _ _).mpr ⟨hvalid, by simp [q,d]⟩, by simp [sequence,q,d], ?_⟩
  rw [readOutput_formula, ite_eq_left hvalid]
  simp [recordedOutput,q,d]

theorem graph_eval (e x y : M) : graph.val.Evalb ![e,x,y] ↔ UniformTrace.graph.val.Evalb ![e,x,y] := by
  have correct (q z : M) (hq : computation.val.Evalb ![e,x,q])
      (hz : outputGraph.val.Evalb ![q,z]) : UniformTrace.graph.val.Evalb ![e,x,z] := by
    obtain rfl := (output_eval q z).mp hz
    exact (graph_iff_computationSequence e x _).mpr ⟨_, accepted_sequence _ _ _ hq⟩
  rw [KleeneComputation.graph_iff_computation computation outputGraph e x y
    (fun q => ⟨_, (output_eval q _).mpr rfl⟩)
    (fun q r z w hq hr hz hw => UniformTrace.output_unique e x z w (correct q z hq hz) (correct r w hr hw))]
  constructor
  · rintro ⟨q,hq,hy⟩
    exact correct q y hq hy
  · intro h
    obtain ⟨v,hv⟩ := (graph_iff_computationSequence e x y).mp h
    obtain ⟨q,hq,_,hy⟩ := encode_sequence e x v y hv
    exact ⟨q,hq,(output_eval q y).mpr hy.symm⟩

end Models

def graphSentence : ArithmeticSentence := let H := UniformTrace.graph
  “∀ e x y, !graph.val e x y ↔ !H.val e x y”

theorem graph_PA : 𝗣𝗔 ⊢ graphSentence := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff, graphSentence] using graph_eval (M := M)

theorem computation_primrec : PrimrecPred (fun p : ℕ × ℕ × ℕ =>
    computation.val.Evalb ![p.1,p.2.1,p.2.2]) := CertificateNumbering.triple_primrec computation

theorem output_primrec : Primrec (readOutput : ℕ → ℕ) := by
  have hle (q : ℕ) : Nat.le (readOutput q) q := by
    rcases Arithmetic.le_def.mp (readOutput_le q) with he | ht
    · exact Nat.le_of_eq he
    · exact Nat.le_of_lt ht
  apply Primrec.of_graph ⟨id, Primrec.id, hle⟩
  have h := (delta0_primrec Empty.elim output.sigma_prop).comp
    (Primrec.vector_cons.comp Primrec.fst
      (Primrec.vector_cons.comp Primrec.snd (Primrec.const List.Vector.nil)))
  exact h.of_eq fun p => by
    change _ ↔ readOutput p.1 = p.2
    rw [eq_comm, ← output_eval]
    simp [List.Vector.cons_get, Semiformula.Evalb, outputGraph]

end CategoricalEssentialIncompleteness.V46.SequenceComputationNumbering
