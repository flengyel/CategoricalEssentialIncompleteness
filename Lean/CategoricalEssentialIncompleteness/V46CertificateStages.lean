/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46CertificateNumbering
public import Foundation.FirstOrder.Arithmetic.R0.Representation

/-! # Bounded stages and paired traces for the history evaluator

A successful stage returns one more than the output of the least accepted computation
code. Its value is bounded by one more than the stage. A trace pairs the first successful
stage with its output using the Foundation pairing.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.CertificateNumbering

def boundedStage : 𝚺₀.Semisentence 4 := let L := KleeneComputation.least computation
  .mkSigma “e x h o. (o=0 ∧ ∀ q < h+1, ¬!computation.val e x q) ∨
    ∃ q < h+1, ∃ y < q+1, !L.val e x q ∧ !output.val q y ∧ o=y+1”

def pairedTrace : 𝚺₀.Semisentence 3 := .mkSigma
  “e x t. ∃ h < t+1, ∃ y < t+1, !pairDef.val t h y ∧
    !boundedStage.val e x h (y+1) ∧ ∀ r < h, !boundedStage.val e x r 0”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem readOutput_le (q : M) : readOutput q ≤ q := by
  classical
  by_cases h : valid.val.Evalb ![q]
  · simpa [readOutput,h] using le_trans (pi₁_le_self (π₂ q)) (pi₂_le_self q)
  · simp [readOutput,h]

theorem boundedStage_eval (e x h o : M) : boundedStage.val.Evalb ![e,x,h,o] ↔
    (o = 0 ∧ ∀ q ≤ h, ¬ computation.val.Evalb ![e,x,q]) ∨
    ∃ q ≤ h, (KleeneComputation.least computation).val.Evalb ![e,x,q] ∧ o = readOutput q + 1 := by
  have he : boundedStage.val.Evalb ![e,x,h,o] ↔
      (o = 0 ∧ ∀ q ≤ h, ¬ computation.val.Evalb ![e,x,q]) ∨
      ∃ q ≤ h, ∃ y ≤ q, (KleeneComputation.least computation).val.Evalb ![e,x,q] ∧
        outputGraph.val.Evalb ![q,y] ∧ o=y+1 := by
    simp only [boundedStage,outputGraph]
    simp [Arithmetic.lt_succ_iff_le]
  rw [he]
  apply or_congr Iff.rfl
  apply exists_congr
  intro q
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨y,_,hq,hy,ho⟩
    exact ⟨hq,ho.trans (congrArg (fun z : M => z+1) ((output_eval q y).mp hy))⟩
  · rintro ⟨hq,ho⟩
    exact ⟨readOutput q,readOutput_le q,hq,(output_eval _ _).mpr rfl,ho⟩

theorem stage_iff (e x h o : M) : boundedStage.val.Evalb ![e,x,h,o] ↔
    (KleeneComputation.stage computation outputGraph).val.Evalb ![e,x,h,o] := by
  rw [boundedStage_eval]
  simp [KleeneComputation.stage,Arithmetic.lt_succ_iff_le,output_eval]

theorem stage_existsUnique (e x h : M) : ∃! o : M, boundedStage.val.Evalb ![e,x,h,o] := by
  classical
  by_cases halts : ∃ q ≤ h, computation.val.Evalb ![e,x,q]
  · obtain ⟨q,hq,hcomp⟩ := halts
    let : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
    have hd : 𝚺₁.DefinablePred (fun r : M => computation.val.Evalb ![e,x,r]) := by
      let C : 𝚺₀.Semiformula M 3 := computation.rew Rew.emb
      exact ⟨.mkSigma “r. !C.val &e &x r”,by intro v; simp [C]⟩
    obtain ⟨r,hr,hmin⟩ := InductionOnHierarchy.least_number 𝚺 1 hd hcomp
    have hleast := (KleeneComputation.least_eval computation e x r).mpr ⟨hr,hmin⟩
    have hrh : r ≤ h := le_trans (le_of_not_gt fun hn => hmin q hn hcomp) hq
    refine ⟨readOutput r + 1,(boundedStage_eval e x h _).mpr (Or.inr ⟨r,hrh,hleast,rfl⟩),?_⟩
    intro o ho
    rcases (boundedStage_eval e x h o).mp ho with ⟨_,hz⟩ | ⟨s,_,hs,ho⟩
    · exact (hz q hq hcomp).elim
    · obtain rfl := KleeneComputation.least_unique computation e x r s hleast hs
      exact ho
  · have hn : ∀ q ≤ h, ¬ computation.val.Evalb ![e,x,q] := fun q hq hcomp => halts ⟨q,hq,hcomp⟩
    refine ⟨0,(boundedStage_eval e x h 0).mpr (Or.inl ⟨rfl,hn⟩),?_⟩
    intro o ho
    rcases (boundedStage_eval e x h o).mp ho with ⟨hzero,_⟩ | ⟨q,hq,hc,_⟩
    · exact hzero
    · exact (hn q hq ((KleeneComputation.least_eval computation e x q).mp hc).1).elim

def stageValue (e x h : M) : M := Classical.choose (stage_existsUnique e x h)

theorem stage_value (e x h o : M) : boundedStage.val.Evalb ![e,x,h,o] ↔ o = stageValue e x h := by
  have hs := Classical.choose_spec (stage_existsUnique e x h)
  exact ⟨fun ho => hs.2 o ho,fun he => he ▸ hs.1⟩

theorem stage_le (e x h : M) : stageValue e x h ≤ h+1 := by
  have hs := (stage_value e x h _).mpr rfl
  rcases (boundedStage_eval e x h _).mp hs with ⟨he,_⟩ | ⟨q,hq,_,he⟩
  · rw [he]
    exact zero_le
  · rw [he]
    exact add_le_add_left (le_trans (readOutput_le q) hq) 1

theorem pairedTrace_eval (e x t : M) : pairedTrace.val.Evalb ![e,x,t] ↔
    (KleeneComputation.trace computation outputGraph).val.Evalb ![e,x,π₁ t,π₂ t] := by
  have he : pairedTrace.val.Evalb ![e,x,t] ↔
      ∃ h ≤ t, ∃ y ≤ t, t=⟪h,y⟫ ∧ boundedStage.val.Evalb ![e,x,h,y+1] ∧
        ∀ r < h, boundedStage.val.Evalb ![e,x,r,0] := by
    simp [pairedTrace,Arithmetic.lt_succ_iff_le]
  rw [he]
  have htrace (h y : M) : (KleeneComputation.trace computation outputGraph).val.Evalb ![e,x,h,y] ↔
      boundedStage.val.Evalb ![e,x,h,y+1] ∧ ∀ r < h, boundedStage.val.Evalb ![e,x,r,0] := by
    simp [KleeneComputation.trace,stage_iff]
  constructor
  · rintro ⟨h,_,y,_,rfl,hs,hr⟩
    simpa using (htrace h y).mpr ⟨hs,hr⟩
  · intro ht
    exact ⟨_,pi₁_le_self t,_,pi₂_le_self t,(pair_unpair t).symm,(htrace _ _).mp ht⟩

theorem graph_iff_pairedTrace (e x y : M) : graph.val.Evalb ![e,x,y] ↔
    ∃ t : M, pairedTrace.val.Evalb ![e,x,t] ∧ π₂ t = y := by
  rw [KleeneComputation.graph_eval]
  constructor
  · rintro ⟨h,ht⟩
    refine ⟨⟪h,y⟫,(pairedTrace_eval _ _ _).mpr (by simpa using ht),pi₂_pair _ _⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨π₁ t,(pairedTrace_eval _ _ _).mp ht⟩

end Models

theorem triple_primrec (B : 𝚺₀.Semisentence 3) :
    PrimrecPred (fun p : ℕ × ℕ × ℕ => B.val.Evalb ![p.1,p.2.1,p.2.2]) := by
  have h := (delta0_primrec Empty.elim B.sigma_prop).comp
    (Primrec.vector_cons.comp Primrec.fst
      (Primrec.vector_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.vector_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const List.Vector.nil))))
  exact h.of_eq fun p => by simp [List.Vector.cons_get,Semiformula.Evalb]

theorem computation_primrec : PrimrecPred (fun p : ℕ × ℕ × ℕ =>
    computation.val.Evalb ![p.1,p.2.1,p.2.2]) := triple_primrec computation

theorem trace_primrec : PrimrecPred (fun p : ℕ × ℕ × ℕ =>
    pairedTrace.val.Evalb ![p.1,p.2.1,p.2.2]) := triple_primrec pairedTrace

private theorem nat_le {a b : ℕ} (h : @LE.le ℕ instLE_foundation a b) : Nat.le a b := by
  rcases Arithmetic.le_def.mp h with he | ht
  · exact Nat.le_of_eq he
  · exact Nat.le_of_lt ht

theorem output_primrec : Primrec (readOutput : ℕ → ℕ) := by
  apply Primrec.of_graph ⟨id,Primrec.id,fun q => nat_le (readOutput_le q)⟩
  have h := (delta0_primrec Empty.elim output.sigma_prop).comp
    (Primrec.vector_cons.comp Primrec.fst
      (Primrec.vector_cons.comp Primrec.snd (Primrec.const List.Vector.nil)))
  exact h.of_eq fun p => by
    change _ ↔ readOutput p.1 = p.2
    rw [eq_comm, ← output_eval]
    simp [List.Vector.cons_get, Semiformula.Evalb, outputGraph]

theorem stage_primrec : Primrec (fun p : ℕ × ℕ × ℕ => stageValue p.1 p.2.1 p.2.2) := by
  apply Primrec.of_graph ⟨_,Primrec.succ.comp (Primrec.snd.comp Primrec.snd),fun p => nat_le (stage_le p.1 p.2.1 p.2.2)⟩
  have h := (delta0_primrec Empty.elim boundedStage.sigma_prop).comp
    (Primrec.vector_cons.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.vector_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.vector_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.vector_cons.comp Primrec.snd (Primrec.const List.Vector.nil)))))
  exact h.of_eq fun p => by
    change _ ↔ stageValue p.1.1 p.1.2.1 p.1.2.2 = p.2
    rw [eq_comm, ← stage_value]
    simp [List.Vector.cons_get, Semiformula.Evalb]

def pairedTraceSentence : ArithmeticSentence :=
  “∀ e x y, !graph.val e x y ↔ ∃ t, !pairedTrace.val e x t ∧ !pi₂Def.val y t”

theorem pairedTrace_PA : 𝗣𝗔 ⊢ pairedTraceSentence := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,pairedTraceSentence,eq_comm] using graph_iff_pairedTrace (M := M)

end CategoricalEssentialIncompleteness.V46.CertificateNumbering

namespace CategoricalEssentialIncompleteness.V46.KleeneComputation

/-- For a program pairing with graph `P(t,h,y)`, a single trace code stores
the first successful stage and its output. -/
def traceCode (K : 𝚺₀.Semisentence 3) (U : Graph) (P : 𝚺₁.Semisentence 3) :
    𝚺₁.Semisentence 3 := let R := trace K U
  .mkSigma “e x t. ∃ h y, !P.val t h y ∧ !R.val e x h y”

theorem traceCode_eval (K : 𝚺₀.Semisentence 3) (U : Graph) (P : 𝚺₁.Semisentence 3)
    {M : Type} [ORingStructure M] (e x t : M) : (traceCode K U P).val.Evalb ![e,x,t] ↔
      ∃ h y : M, P.val.Evalb ![t,h,y] ∧ (trace K U).val.Evalb ![e,x,h,y] := by
  simp [traceCode]

def traceCodeGraphSentence (K : 𝚺₀.Semisentence 3) (U : Graph) (P : 𝚺₁.Semisentence 3) :
    ArithmeticSentence := let G := graph K U
  let R := traceCode K U P
  “∀ e x y, !G.val e x y ↔ ∃ t, !R.val e x t ∧ ∃ h, !P.val t h y”

/-- If PA proves that every stage and output have a pair code with unique coordinates,
then PA proves that projecting the output from a coded trace gives the computation graph. -/
theorem traceCodeGraph_PA (K : 𝚺₀.Semisentence 3) (U : Graph) (P : 𝚺₁.Semisentence 3)
    (hP : 𝗣𝗔 ⊢ pairingSentence P) : 𝗣𝗔 ⊢ traceCodeGraphSentence K U P := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have hp := consequence_iff.mp (Theory.Proof.sound hP) M inferInstance
  have hpair : (∀ h y : M, ∃ t : M, P.val.Evalb ![t,h,y]) ∧
      ∀ t h y h' y' : M, P.val.Evalb ![t,h,y] → P.val.Evalb ![t,h',y'] → h = h' ∧ y = y' := by
    simpa [models_iff, pairingSentence] using hp
  simp [models_iff, traceCodeGraphSentence, traceCode_eval, graph_eval]
  intro e x y
  constructor
  · rintro ⟨h, ht⟩
    obtain ⟨t, hp⟩ := hpair.1 h y
    exact ⟨t, ⟨h, y, hp, ht⟩, h, hp⟩
  · rintro ⟨t, ⟨h, y', hp, ht⟩, h', hp'⟩
    obtain ⟨_, rfl⟩ := hpair.2 t h y' h' y hp hp'
    exact ⟨h, ht⟩

end CategoricalEssentialIncompleteness.V46.KleeneComputation
