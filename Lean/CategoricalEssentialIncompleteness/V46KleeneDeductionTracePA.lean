/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrincipalComputationPA
public import CategoricalEssentialIncompleteness.V46KleeneFirstStageTrace

/-! # The first successful stage for Kleene's equational deductions

Section 6.1 tests computations through a given stage. With Kleene's §57
predicate the first success is the least accepted Df13 deduction, and Df15
reads the output from that deduction. The trace uses the pairing supplied by
the program numbering.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates

def stageFormula (K : 𝚫₁.Semisentence 3) (U : Graph) : 𝚺₁.Semisentence 4 :=
  .mkSigma “e x h o. (o=0 ∧ ∀ q<h+1, ¬!K.pi.val e x q) ∨
    ∃ q<h+1, ∃ y, !K.sigma.val e x q ∧ !U.val q y ∧ o=y+1”

def stageGraph : 𝚺₁.Semisentence 4 := stageFormula firstAcceptedTest Arithmetic.rawOutputGraph

def firstStageFormula (S : 𝚺₁.Semisentence 4) : 𝚺₁.Semisentence 4 :=
  .mkSigma “e x h y. !S.val e x h (y+1) ∧ ∀ r<h, !S.val e x r 0”

def firstStage : 𝚺₁.Semisentence 4 := firstStageFormula stageGraph

def pairedTrace (P : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 3 := let R := firstStage
  .mkSigma “e x t. ∃ h y, !P.val t h y ∧ !R.val e x h y”

def stageSentence (S : 𝚺₁.Semisentence 4) (P T G : 𝚺₁.Semisentence 3) : ArithmeticSentence :=
  “(∀ e x h, ∃! o, !S.val e x h o) ∧
     ∀ e x y, !G.val e x y ↔ ∃ t, !T.val e x t ∧ ∃ h, !P.val t h y”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem stageFormula_eval (K : 𝚫₁.Semisentence 3) (U : Graph) (e x h o : M) :
    (stageFormula K U).val.Evalb ![e,x,h,o] ↔
      (o=0 ∧ ∀ q≤h, ¬K.pi.val.Evalb ![e,x,q]) ∨
      ∃ q≤h, ∃ y : M, K.sigma.val.Evalb ![e,x,q] ∧ U.val.Evalb ![q,y] ∧ o=y+1 := by
  simp [stageFormula,FFL.FirstOrder.Arithmetic.lt_succ_iff_le]

theorem stageGraph_eval (e x h o : M) : stageGraph.val.Evalb ![e,x,h,o] ↔
    (o=0 ∧ ∀ q≤h, ¬firstAccepted e x q) ∨
    ∃ q≤h, ∃ y : M, firstAccepted e x q ∧ Arithmetic.rawOutputGraph.val.Evalb ![q,y] ∧ o=y+1 := by
  simpa only [stageGraph,firstAccepted_sigma,firstAccepted_pi] using
    stageFormula_eval firstAcceptedTest Arithmetic.rawOutputGraph e x h o

theorem stageGraph_unique (e x h : M) : ∃! o : M, stageGraph.val.Evalb ![e,x,h,o] := by
  classical
  by_cases hk : ∃ q≤h, firstAccepted e x q
  · obtain ⟨q,hq,hk⟩ := hk
    obtain ⟨y,hy,hu⟩ := Arithmetic.output_existsUnique (M:=M) q
    refine ⟨y+1,(stageGraph_eval _ _ _ _).mpr (.inr ⟨q,hq,y,hk,hy,rfl⟩),?_⟩
    intro o ho
    rcases (stageGraph_eval _ _ _ _).mp ho with ⟨_,hn⟩ | ⟨r,_,v,hr,hv,rfl⟩
    · exact (hn q hq hk).elim
    · obtain rfl := firstAccepted_unique hr hk
      rw [hu v hv]
  · have hn (q : M) (hq : q≤h) (hr : firstAccepted e x q) := hk ⟨q,hq,hr⟩
    refine ⟨0,(stageGraph_eval _ _ _ _).mpr (.inl ⟨rfl,hn⟩),?_⟩
    intro o ho
    rcases (stageGraph_eval _ _ _ _).mp ho with ⟨he,_⟩ | ⟨q,hq,_,hr,_⟩
    · exact he
    · exact (hn q hq hr).elim

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem firstStageFormula_eval (S : 𝚺₁.Semisentence 4) (e x h y : M) :
    (firstStageFormula S).val.Evalb ![e,x,h,y] ↔ S.val.Evalb ![e,x,h,y+1] ∧
      ∀ r<h, S.val.Evalb ![e,x,r,0] := by
  simp [firstStageFormula]

theorem firstStage_eval (e x h y : M) : firstStage.val.Evalb ![e,x,h,y] ↔
    firstAccepted e x h ∧ Arithmetic.rawOutputGraph.val.Evalb ![h,y] := by
  have he : firstStage.val.Evalb ![e,x,h,y] ↔
      (∃ q≤h, firstAccepted e x q ∧ Arithmetic.rawOutputGraph.val.Evalb ![q,y]) ∧
      ∀ r<h, ∀ q≤r, ¬firstAccepted e x q := by
    rw [firstStage,firstStageFormula_eval]
    simp [stageGraph_eval]
  rw [he]
  constructor
  · rintro ⟨⟨q,hq,hk,hy⟩,hn⟩
    obtain rfl : q=h := le_antisymm hq (le_of_not_gt fun lt => hn q lt q le_rfl hk)
    exact ⟨hk,hy⟩
  · rintro ⟨hk,hy⟩
    exact ⟨⟨h,le_rfl,hk,hy⟩,fun r hr q hq h' => (lt_of_le_of_lt hq hr).ne (firstAccepted_unique h' hk)⟩

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem pairedTrace_eval (P : 𝚺₁.Semisentence 3) (e x t : M) :
    (pairedTrace P).val.Evalb ![e,x,t] ↔
    ∃ h y : M, P.val.Evalb ![t,h,y] ∧ firstStage.val.Evalb ![e,x,h,y] := by
  simp [pairedTrace]

theorem graph_iff_paired_trace (P : 𝚺₁.Semisentence 3) (hp : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence P)
    (e x y : M) : computationGraph.val.Evalb ![e,x,y] ↔
      ∃ t : M, (pairedTrace P).val.Evalb ![e,x,t] ∧ ∃ h : M, P.val.Evalb ![t,h,y] := by
  have hpM := consequence_iff.mp (Theory.Proof.sound hp) M inferInstance
  have pair : (∀ h y : M, ∃ t : M, P.val.Evalb ![t,h,y]) ∧
      ∀ t h y k v : M, P.val.Evalb ![t,h,y] → P.val.Evalb ![t,k,v] → h=k ∧ y=v := by
    simpa [models_iff,KleeneComputation.pairingSentence] using hpM
  rw [computationGraph_eval]
  constructor
  · rintro ⟨h,hk,hy⟩
    obtain ⟨t,ht⟩ := pair.1 h y
    exact ⟨t,(pairedTrace_eval P e x t).mpr ⟨h,y,ht,(firstStage_eval _ _ _ _).mpr ⟨hk,hy⟩⟩,h,ht⟩
  · rintro ⟨t,ht,k,hk⟩
    obtain ⟨h,v,hp',hv⟩ := (pairedTrace_eval P e x t).mp ht
    obtain ⟨_,rfl⟩ := pair.2 t h v k y hp' hk
    exact ⟨h,(firstStage_eval _ _ _ _).mp hv⟩

end Models

private theorem stageSentence_eval (S : 𝚺₁.Semisentence 4) (P T G : 𝚺₁.Semisentence 3)
    {M : Type} [ORingStructure M] :
    M↓[ℒₒᵣ] ⊧ stageSentence S P T G ↔
      (∀ e x h : M, ∃! o : M, S.val.Evalb ![e,x,h,o]) ∧
      ∀ e x y : M, G.val.Evalb ![e,x,y] ↔
        ∃ t : M, T.val.Evalb ![e,x,t] ∧ ∃ k : M, P.val.Evalb ![t,k,y] := by
  simp [models_iff,stageSentence]

theorem stage_PA (P : 𝚺₁.Semisentence 3) (hp : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence P) :
    𝗣𝗔 ⊢ stageSentence stageGraph P (pairedTrace P) computationGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact (stageSentence_eval _ _ _ _).mpr ⟨stageGraph_unique,graph_iff_paired_trace P hp⟩

theorem stageGraph_nat (e x h o : ℕ) :
    stageGraph.val.Evalb ![e,x,h,o] ↔ o=FirstStage.numericalStage (e,x,h) := by
  rw [←FirstStage.numericalStage_iff,stageGraph_eval,FirstStage.stage_iff]
  simp only [firstAccepted_nat,Arithmetization.least_nat,Arithmetization.output]

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
