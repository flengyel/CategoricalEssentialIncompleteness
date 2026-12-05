/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneDeductionCompilerPA

/-! # The two original traces in the composition proof of Lemma 6.1

The projections of each trace are its first accepted native deduction
and the output of Df15. The successful trace pair is unique, so the
search over such pairs returns the final output at its least witness.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.SourceTraceComposition
open KleeneEquational.Arithmetic
local notation "G" => computationGraph

def traceFormula (K : 𝚫₁.Semisentence 3) (U : 𝚺₁.Semisentence 2) : 𝚫₁.Semisentence 3 := .mkDelta
  (.mkSigma “e x t. ∃ h y, !pi₁Def.val h t ∧ !pi₂Def.val y t ∧ !K.sigma.val e x h ∧ !U.val h y”)
  (.mkPi “e x t. ∀ h y, !pi₁Def.val h t → !pi₂Def.val y t →
    !K.pi.val e x h ∧ ∀ r, !U.val h r → r=y”)

def traceTest := traceFormula firstAcceptedTest rawOutputGraph

def pairFormula (T : 𝚫₁.Semisentence 3) : 𝚫₁.Semisentence 4 := .mkDelta
  (.mkSigma “f e x w. ∃ t u m, !pi₁Def.val t w ∧ !pi₂Def.val u w ∧ !pi₂Def.val m t ∧
    !T.sigma.val e x t ∧ !T.sigma.val f m u”)
  (.mkPi “f e x w. ∀ t u m, !pi₁Def.val t w → !pi₂Def.val u w → !pi₂Def.val m t →
    !T.pi.val e x t ∧ !T.pi.val f m u”)

def pairTest := pairFormula traceTest

def resultFormula (B : 𝚫₁.Semisentence 4) : 𝚺₁.Semisentence 4 :=
  .mkSigma “f e x z. ∃ w, !B.sigma.val f e x w ∧ (∀ r<w, ¬!B.pi.val f e x r) ∧
    ∃ u, !pi₂Def.val u w ∧ !pi₂Def.val z u”

def resultGraph := resultFormula pairTest

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem originalTrace (e x t : M) : deductionTrace.val.Evalb ![e,x,t] ↔
    firstAccepted e x (π₁ t) ∧ rawOutputGraph.val.Evalb ![π₁ t,π₂ t] := by
  have h := deductionTrace_at e x (π₁ t) (π₂ t)
  simpa only [pair_unpair] using h

private theorem traceFormula_eval (K : 𝚫₁.Semisentence 3) (U : 𝚺₁.Semisentence 2)
    (hs : ∀ e x h : M, K.sigma.val.Evalb ![e,x,h] ↔ firstAccepted e x h)
    (hp : ∀ e x h : M, K.pi.val.Evalb ![e,x,h] ↔ firstAccepted e x h)
    (hu : ∀ h y : M, U.val.Evalb ![h,y] ↔ rawOutputGraph.val.Evalb ![h,y]) (e x t : M) :
    ((traceFormula K U).sigma.val.Evalb ![e,x,t] ↔ deductionTrace.val.Evalb ![e,x,t]) ∧
      ((traceFormula K U).pi.val.Evalb ![e,x,t] ↔ deductionTrace.val.Evalb ![e,x,t]) := by
  have hread (h y : M) : (∀ r : M, rawOutputGraph.val.Evalb ![h,r] → r=y) ↔ rawOutputGraph.val.Evalb ![h,y] := by
    obtain ⟨w,hw,uniq⟩ := output_existsUnique h
    exact ⟨fun hl => hl w hw ▸ hw,fun hy r hr => (uniq r hr).trans (uniq y hy).symm⟩
  simp [traceFormula,hs,hp,hu,hread,originalTrace]

theorem trace_sigma (e x t : M) : traceTest.sigma.val.Evalb ![e,x,t] ↔ deductionTrace.val.Evalb ![e,x,t] :=
  (traceFormula_eval firstAcceptedTest rawOutputGraph firstAccepted_sigma firstAccepted_pi (fun _ _ => Iff.rfl) e x t).1

theorem trace_pi (e x t : M) : traceTest.pi.val.Evalb ![e,x,t] ↔ deductionTrace.val.Evalb ![e,x,t] :=
  (traceFormula_eval firstAcceptedTest rawOutputGraph firstAccepted_sigma firstAccepted_pi (fun _ _ => Iff.rfl) e x t).2

def pairPasses (f e x w : M) : Prop :=
  deductionTrace.val.Evalb ![e,x,π₁ w] ∧ deductionTrace.val.Evalb ![f,π₂ (π₁ w),π₂ w]

private theorem pairFormula_eval (T : 𝚫₁.Semisentence 3)
    (hs : ∀ e x t : M, T.sigma.val.Evalb ![e,x,t] ↔ deductionTrace.val.Evalb ![e,x,t])
    (hp : ∀ e x t : M, T.pi.val.Evalb ![e,x,t] ↔ deductionTrace.val.Evalb ![e,x,t]) (f e x w : M) :
    ((pairFormula T).sigma.val.Evalb ![f,e,x,w] ↔ pairPasses f e x w) ∧
      ((pairFormula T).pi.val.Evalb ![f,e,x,w] ↔ pairPasses f e x w) := by
  simp [pairFormula,hs,hp,pairPasses]
  constructor
  · intro h
    exact h _ _ _ rfl rfl rfl
  · rintro h _ _ _ rfl rfl rfl
    exact h

theorem pair_sigma (f e x w : M) : pairTest.sigma.val.Evalb ![f,e,x,w] ↔ pairPasses f e x w :=
  (pairFormula_eval traceTest trace_sigma trace_pi f e x w).1

theorem pair_pi (f e x w : M) : pairTest.pi.val.Evalb ![f,e,x,w] ↔ pairPasses f e x w :=
  (pairFormula_eval traceTest trace_sigma trace_pi f e x w).2

theorem pair_unique {f e x w r : M} (hw : pairPasses f e x w) (hr : pairPasses f e x r) : w=r := by
  have ht := deductionTrace_functional hw.1 hr.1
  have hu := deductionTrace_functional hw.2 (by simpa only [ht] using hr.2)
  exact (pair_unpair w).symm.trans ((congrArg₂ (fun a b : M => ⟪a,b⟫) ht hu).trans (pair_unpair r))

theorem graph_trace (e x y : M) : (G).val.Evalb ![e,x,y] ↔
    ∃ t : M, deductionTrace.val.Evalb ![e,x,t] ∧ y=π₂ t := by
  rw [computationGraph_eval]
  constructor
  · rintro ⟨w,hw,hy⟩
    exact ⟨⟪w,y⟫,(deductionTrace_at e x w y).mpr ⟨hw,hy⟩,by simp⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨π₁ t,(originalTrace e x t).mp ht⟩

private theorem resultFormula_eval (B : 𝚫₁.Semisentence 4)
    (hs : ∀ f e x w : M, B.sigma.val.Evalb ![f,e,x,w] ↔ pairPasses f e x w)
    (hp : ∀ f e x w : M, B.pi.val.Evalb ![f,e,x,w] ↔ pairPasses f e x w) (f e x z : M) :
    (resultFormula B).val.Evalb ![f,e,x,z] ↔ ∃ w : M, pairPasses f e x w ∧
      (∀ r<w, ¬pairPasses f e x r) ∧ z=π₂ (π₂ w) := by
  simp [resultFormula,hs,hp]

theorem result_eval (f e x z : M) : resultGraph.val.Evalb ![f,e,x,z] ↔
    ∃ y : M, (G).val.Evalb ![e,x,y] ∧ (G).val.Evalb ![f,y,z] := by
  rw [resultGraph,resultFormula_eval pairTest pair_sigma pair_pi]
  constructor
  · rintro ⟨w,hw,_,rfl⟩
    exact ⟨π₂ (π₁ w),(graph_trace _ _ _).mpr ⟨π₁ w,hw.1,rfl⟩,
      (graph_trace _ _ _).mpr ⟨π₂ w,hw.2,rfl⟩⟩
  · rintro ⟨y,he,hf⟩
    obtain ⟨t,ht,rfl⟩ := (graph_trace _ _ _).mp he
    obtain ⟨u,hu,rfl⟩ := (graph_trace _ _ _).mp hf
    have hw : pairPasses f e x ⟪t,u⟫ := by simpa only [pairPasses,pi₁_pair,pi₂_pair] using And.intro ht hu
    exact ⟨_,hw,fun r hr hh => (ne_of_lt hr) (pair_unique hh hw),by simp⟩

end Models

theorem trace_primrec : PrimrecPred (fun p : ℕ × ℕ × ℕ => deductionTrace.val.Evalb ![p.1,p.2.1,p.2.2]) := by
  have hstage : Primrec (fun p : ℕ × ℕ × ℕ => π₁ p.2.2) :=
    SyntacticSyntax.NatVectors.pi1_primrec.comp (Primrec.snd.comp Primrec.snd)
  have hvalue : Primrec (fun p : ℕ × ℕ × ℕ => π₂ p.2.2) :=
    SyntacticSyntax.NatVectors.pi2_primrec.comp (Primrec.snd.comp Primrec.snd)
  have hk := leastDeduction_primrec.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair hstage))
  apply (hk.and (Primrec.eq.comp hvalue (rawOutput_primrec.comp hstage))).of_eq
  intro p
  rw [originalTrace,firstAccepted_nat,output_nat]

theorem pair_primrec : PrimrecPred (fun p : ℕ × ℕ × ℕ × ℕ => pairPasses p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hw : Primrec (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have ht := SyntacticSyntax.NatVectors.pi1_primrec.comp hw
  have hu := SyntacticSyntax.NatVectors.pi2_primrec.comp hw
  exact (trace_primrec.comp ((Primrec.fst.comp Primrec.snd).pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair ht))).and
    (trace_primrec.comp (Primrec.fst.pair ((SyntacticSyntax.NatVectors.pi2_primrec.comp ht).pair hu)))

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.SourceTraceComposition
