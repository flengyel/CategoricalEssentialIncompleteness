/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneTwoFactsPA

/-! # Outputs of two accepted deductions in one equational system

For the initial deductions of two ground equations with a common left side,
Df15 reads the respective right sides. The least-code convention of §57
selects the smaller result.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundSection
open KleeneEquational.Arithmetic

theorem raw_row {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (b r s y : M) (hy : y=r ∨ y=s) :
    accepted (twoFacts b r s) b (program b y) ∧ rawOutputGraph.val.Evalb ![program b y,y] := by
  have hg : groundRows (twoFacts b r s) := by
    intro c hc
    exact ((twoFacts_members _ _ _ _).mp hc).elim (fun h => ⟨b,r,h⟩) (fun h => ⟨b,s,h⟩)
  have hm : memberAt (twoFacts b r s) (equation b y) := (twoFacts_members _ _ _ _).mpr
    (hy.imp (congrArg (equation b)) (congrArg (equation b)))
  have ha := (accepted_iff_row hg b (program b y)).mpr ⟨y,hm,rfl⟩
  refine ⟨ha,(principalConclusion_output ha.2 y).mpr ?_⟩
  rw [program,coordinate_zero_power,equation,equation_right]

def disagreementSentence (K G : 𝚺₁.Semisentence 3) (U : 𝚺₁.Semisentence 2) : ArithmeticSentence :=
  “∃ e x p q, !K.val e x p ∧ !U.val p 0 ∧ !K.val e x q ∧ !U.val q 1 ∧
       !G.val e x 0 ∧ ¬!G.val e x 1”

private theorem disagreement_eval (K G : 𝚺₁.Semisentence 3) (U : 𝚺₁.Semisentence 2)
    {M : Type} [ORingStructure M] : M↓[ℒₒᵣ] ⊧ disagreementSentence K G U ↔
      ∃ e x p q : M, K.val.Evalb ![e,x,p] ∧ U.val.Evalb ![p,0] ∧
        K.val.Evalb ![e,x,q] ∧ U.val.Evalb ![q,1] ∧ G.val.Evalb ![e,x,0] ∧ ¬G.val.Evalb ![e,x,1] := by
  simp [models_iff,disagreementSentence]

theorem disagreement_PA : 𝗣𝗔 ⊢ disagreementSentence acceptedTest.sigma computationGraph rawOutputGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  apply (disagreement_eval _ _ _).mpr
  let b : M := 0
  obtain ⟨har,hr⟩ := raw_row b 0 1 0 (.inl rfl)
  obtain ⟨has,hs⟩ := raw_row b 0 1 1 (.inr rfl)
  refine ⟨twoFacts b 0 1,b,program b 0,program b 1,(accepted_sigma _ _ _).mpr har,hr,
    (accepted_sigma _ _ _).mpr has,hs,?_,?_⟩
  · exact (graph_iff_two_facts b 0 1 b 0).mpr ⟨rfl,(min_eq_left ((_root_.zero_lt_one : (0:M)<1).le)).symm⟩
  · intro h
    exact _root_.one_ne_zero (((graph_iff_two_facts b 0 1 b 1).mp h).2.trans (min_eq_left ((_root_.zero_lt_one : (0:M)<1).le)))

#print axioms raw_row
#print axioms graph_iff_least_row
#print axioms graph_iff_two_facts
#print axioms disagreement_PA

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundSection
