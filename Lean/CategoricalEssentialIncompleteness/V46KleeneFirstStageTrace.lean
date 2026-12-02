/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneEquationalEvaluation

/-! # First successful stages for Kleene’s equational predicate

Section 6 first tests the computation codes bounded by a stage. For Kleene’s
T₁ of §57, there is at most one such code. The stage function is primitive
recursive and PA identifies the paired first-stage trace with the evaluation
graph of the equational system.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
open CategoricalEssentialIncompleteness.V46
open CategoricalEssentialIncompleteness.V46.KleeneEquational
open CategoricalEssentialIncompleteness.V46.KleeneEquational.Arithmetization

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.FirstStage

def leastPi : 𝚷₁.Semisentence 3 := .mkPi “e x q.
  !successfulPi.val e x q ∧ ∀ r < q, ¬!successful.val e x r”

/-- The stage returns zero until the first passing code and then the successor of its output. -/
def stage : 𝚺₁.Semisentence 4 := .mkSigma “e x h o.
  (o = 0 ∧ ∀ q < h+1, ¬!leastPi.val e x q) ∨
  ∃ q y, q < h+1 ∧ (!least.val e x q ∧ ∀ r < q, ¬!leastPi.val e x r) ∧
    !output.val q y ∧ o = y+1”

def traceAtStage : 𝚺₁.Semisentence 4 := .mkSigma “e x h y.
  !stage.val e x h (y+1) ∧ ∀ r < h, !stage.val e x r 0”

def traceCode (P : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 3 :=
  .mkSigma “e x t. ∃ h y, !P.val t h y ∧ !traceAtStage.val e x h y”

def traceSentence (P : 𝚺₁.Semisentence 3) : ArithmeticSentence := let R := traceCode P
  “∀ e x y, !graph.val e x y ↔ ∃ t, !R.val e x t ∧ ∃ h, !P.val t h y”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem leastPi_iff (e x q : M) : leastPi.val.Evalb ![e,x,q] ↔ least.val.Evalb ![e,x,q] := by
  simp [leastPi, successfulPi_eval]

theorem least_passing_iff (e x q : M) : (least.val.Evalb ![e,x,q] ∧
    ∀ r < q, ¬ least.val.Evalb ![e,x,r]) ↔ least.val.Evalb ![e,x,q] := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  exact fun r hr h' => hr.ne (least_unique h' h)

theorem stage_iff (e x h o : M) : stage.val.Evalb ![e,x,h,o] ↔
    (o = 0 ∧ ∀ q ≤ h, ¬least.val.Evalb ![e,x,q]) ∨
      ∃ q ≤ h, ∃ y : M, least.val.Evalb ![e,x,q] ∧ output.val.Evalb ![q,y] ∧ o=y+1 := by
  have he : stage.val.Evalb ![e,x,h,o] ↔
      (o = 0 ∧ ∀ q ≤ h, ¬least.val.Evalb ![e,x,q]) ∨
      ∃ q y : M, q ≤ h ∧ least.val.Evalb ![e,x,q] ∧ output.val.Evalb ![q,y] ∧ o=y+1 := by
    simp only [stage]
    simp [Arithmetic.lt_succ_iff_le,leastPi_iff,least_passing_iff,-least_eval]
  rw [he]
  exact or_congr Iff.rfl ⟨fun ⟨q,y,hq,hl,ho,he⟩ => ⟨q,hq,y,hl,ho,he⟩,
    fun ⟨q,hq,y,hl,ho,he⟩ => ⟨q,y,hq,hl,ho,he⟩⟩

theorem stage_existsUnique (e x h : M) : ∃! o : M, stage.val.Evalb ![e,x,h,o] := by
  classical
  by_cases hK : ∃ q ≤ h, least.val.Evalb ![e,x,q]
  · obtain ⟨q,hq,hK⟩ := hK
    obtain ⟨y,hy,hu⟩ := KleeneEquational.Arithmetic.output_existsUnique (M:=M) q
    refine ⟨y+1,(stage_iff _ _ _ _).mpr (Or.inr ⟨q,hq,y,hK,hy,rfl⟩),?_⟩
    intro o ho
    rcases (stage_iff _ _ _ _).mp ho with ⟨_,hn⟩ | ⟨r,_,v,hr,hv,rfl⟩
    · exact (hn q hq hK).elim
    · obtain rfl := least_unique hr hK
      rw [hu _ hv]
  · have hn := fun q hq hk => hK ⟨q,hq,hk⟩
    refine ⟨0,(stage_iff _ _ _ _).mpr (Or.inl ⟨rfl,hn⟩),?_⟩
    intro o ho
    rcases (stage_iff _ _ _ _).mp ho with ⟨rfl,_⟩ | ⟨q,hq,y,hk,_,_⟩
    · rfl
    · exact (hn q hq hk).elim

theorem trace_iff (e x h y : M) : traceAtStage.val.Evalb ![e,x,h,y] ↔
    least.val.Evalb ![e,x,h] ∧ output.val.Evalb ![h,y] := by
  have he : traceAtStage.val.Evalb ![e,x,h,y] ↔
      (∃ q ≤ h, least.val.Evalb ![e,x,q] ∧ output.val.Evalb ![q,y]) ∧
      ∀ r < h, ∀ q ≤ r, ¬least.val.Evalb ![e,x,q] := by
    simp [traceAtStage,stage_iff,-least_eval]
  rw [he]
  constructor
  · rintro ⟨⟨q,hq,hK,hU⟩,hm⟩
    obtain rfl : q=h := le_antisymm hq (le_of_not_gt fun ht => hm q ht q le_rfl hK)
    exact ⟨hK,hU⟩
  · rintro ⟨hK,hU⟩
    exact ⟨⟨h,le_rfl,hK,hU⟩,fun r hr q hq hk => (lt_of_le_of_lt hq hr).ne (least_unique hk hK)⟩
omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem traceCode_eval (P : 𝚺₁.Semisentence 3) (e x t : M) : (traceCode P).val.Evalb ![e,x,t] ↔
    ∃ h y : M, P.val.Evalb ![t,h,y] ∧ traceAtStage.val.Evalb ![e,x,h,y] := by
  simp [traceCode]

end Models

/-- At every internal index the paired first-stage trace computes the historical T₁ graph. -/
theorem paired_graph_PA (P : 𝚺₁.Semisentence 3) (hP : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence P) :
    𝗣𝗔 ⊢ traceSentence P := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have hp := consequence_iff.mp (Theory.Proof.sound hP) M inferInstance
  have hpair : (∀ h y : M, ∃ t : M, P.val.Evalb ![t,h,y]) ∧
      ∀ t h y h' y' : M, P.val.Evalb ![t,h,y] → P.val.Evalb ![t,h',y'] → h = h' ∧ y = y' := by
    simpa [models_iff, KleeneComputation.pairingSentence] using hp
  simp [models_iff,traceSentence,traceCode_eval,trace_iff,-least_eval]
  intro e x y
  constructor
  · rintro ⟨h,hK,hU⟩
    obtain ⟨t,ht⟩ := hpair.1 h y
    exact ⟨t,⟨h,y,ht,hK,hU⟩,h,ht⟩
  · rintro ⟨t,⟨h,v,ht,hK,hU⟩,r,hr⟩
    obtain ⟨_,rfl⟩ := hpair.2 t h v r y ht hr
    exact ⟨h,hK,hU⟩

/-- The Foundation pairing used for history traces gives a concrete trace code. -/
theorem paired_history_trace_PA : 𝗣𝗔 ⊢ traceSentence CertificateParameters.nativePair :=
  paired_graph_PA _ CertificateParameters.nativePair_PA

def boundedDeduction (p : ℕ × ℕ × ℕ) : ℕ :=
  Nat.findGreatest (fun q => leastDeduction p.1 p.2.1 q) p.2.2

private theorem boundedDeduction_primrec : Primrec boundedDeduction :=
  Primrec.nat_findGreatest (Primrec.snd.comp Primrec.snd)
    (leastDeduction_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)))

def numericalStage (p : ℕ × ℕ × ℕ) : ℕ :=
  if leastDeduction p.1 p.2.1 (boundedDeduction p) then rawOutput (boundedDeduction p)+1 else 0

theorem numericalStage_primrec : Primrec numericalStage :=
  Primrec.ite (leastDeduction_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
    boundedDeduction_primrec))) (Primrec.succ.comp (rawOutput_primrec.comp boundedDeduction_primrec)) (Primrec.const 0)

theorem numericalStage_iff (e x h o : ℕ) :
    stage.val.Evalb ![e,x,h,o] ↔ o = numericalStage (e,x,h) := by
  have hle (j p : ℕ) : @LE.le ℕ instLE_foundation j p ↔ Nat.le j p := by
    rw [Arithmetic.le_def]
    exact ⟨fun h => h.elim Nat.le_of_eq Nat.le_of_lt,Nat.eq_or_lt_of_le⟩
  have hb : Nat.le (boundedDeduction (e,x,h)) h := Nat.findGreatest_le _
  rw [stage_iff]
  simp only [hle,least_nat,output_nat,numericalStage]
  by_cases hK : leastDeduction e x (boundedDeduction (e,x,h))
  · simp only [hK,ite_true]
    constructor
    · rintro (⟨_,hn⟩ | ⟨q,_,y,hq,rfl,rfl⟩)
      · exact (hn _ hb hK).elim
      · rw [leastDeduction_unique hq hK]
    · rintro rfl
      exact Or.inr ⟨_,hb,_,hK,rfl,rfl⟩
  · simp only [hK,ite_false]
    have all (q : ℕ) (hq : Nat.le q h) (hk : leastDeduction e x q) : False :=
      hK (Nat.findGreatest_spec hq hk)
    constructor
    · rintro (⟨he,_⟩ | ⟨q,hq,_,hk,_,_⟩)
      · exact he
      · exact (all q hq hk).elim
    · exact fun he => Or.inl ⟨he,all⟩

end CategoricalEssentialIncompleteness.V46.KleeneEquational.FirstStage
