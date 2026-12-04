/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneOriginalTrace
public import CategoricalEssentialIncompleteness.V46KleeneOriginalOutput
public import CategoricalEssentialIncompleteness.V46KleeneDisagreeingDeductionsPA
public import CategoricalEssentialIncompleteness.V46KleenePointwiseComposition

/-! # Changing the bounded representatives in Montagna's Note 1

When two bounded tests have the same least passing code and their readers
agree there, they give the same stage values, paired traces and evaluation
graph in every model of PA. Searching all Df13 deductions gives such a test.
A two-equation system admits an additional output if the minimization is
omitted. A separate bounded test binumerates the computation predicate on
standard numerals while admitting no fixed section that PA proves total.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalTrace
local notation "K" => BoundedRules.firstTest
local notation "U₀" => BoundedValidity.output
local notation "P" => CertificateParameters.nativePair
open KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch

def presentation (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2) : 𝚺₁.Semisentence 3 :=
  ChosenTrace.byTrace (KleeneComputation.traceCode C (OriginalStage.reader R) P)

def presentationLaws (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2) : ArithmeticSentence :=
  “(∀ e x q, !C.val e x q ↔ !(K).val e x q) ∧
    (∀ e x q y, !(K).val e x q → (!R.val q y ↔ !(U₀).val q y))”

def leastPresentationLaws (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2) : ArithmeticSentence :=
  let L := KleeneComputation.least C
  “(∀ e x q, !L.val e x q ↔ !(K).val e x q) ∧
    (∀ e x q y, !(K).val e x q → (!R.val q y ↔ !(U₀).val q y))”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem passing_below (C : 𝚺₀.Semisentence 3) (e x h : M) :
    (∃ q ≤ h, C.val.Evalb ![e,x,q]) ↔
      ∃ q ≤ h, (KleeneComputation.least C).val.Evalb ![e,x,q] := by
  constructor
  · rintro ⟨q,hq,hc⟩
    let : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance
    let D : 𝚺₀.Semiformula M 3 := C.rew Rew.emb
    have hd : 𝚺₁.DefinablePred (fun r : M => C.val.Evalb ![e,x,r]) :=
      ⟨.mkSigma “r. !D.val &e &x r”, by intro v; simp [D]⟩
    obtain ⟨p,hp,hm⟩ := InductionOnHierarchy.least_number 𝚺 1 hd hc
    have hpq : p ≤ q := le_of_not_gt (fun h => hm q h hc)
    exact ⟨p,hpq.trans hq,(KleeneComputation.least_eval C e x p).mpr ⟨hp,hm⟩⟩
  · rintro ⟨q,hq,hl⟩
    exact ⟨q,hq,((KleeneComputation.least_eval C e x q).mp hl).1⟩

/-- Agreement at the least computation and on its output suffices at every search bound. -/
theorem stage_of_least (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2)
    (hc : ∀ e x q : M, (KleeneComputation.least C).val.Evalb ![e,x,q] ↔ (K).val.Evalb ![e,x,q])
    (hr : ∀ e x q y : M, (K).val.Evalb ![e,x,q] → (R.val.Evalb ![q,y] ↔ (U₀).val.Evalb ![q,y]))
    (e x h o : M) :
    (KleeneComputation.stage C (OriginalStage.reader R)).val.Evalb ![e,x,h,o] ↔
      stage.val.Evalb ![e,x,h,o] := by
  rcases FFL.FirstOrder.Arithmetic.zero_or_succ o with rfl | ⟨y,rfl⟩
  · rw [KleeneComputation.stage_zero,KleeneComputation.stage_zero]
    have he : (∃ q ≤ h, C.val.Evalb ![e,x,q]) ↔ ∃ q ≤ h, (K).val.Evalb ![e,x,q] := by
      rw [passing_below C e x h]
      exact exists_congr fun q => and_congr_right fun _ => hc e x q
    simpa only [not_exists,not_and] using not_congr he
  · rw [KleeneComputation.stage_succ,KleeneComputation.stage_succ]
    refine exists_congr fun q => and_congr_right fun _ => ?_
    have hk : (KleeneComputation.least K).val.Evalb ![e,x,q] ↔ (K).val.Evalb ![e,x,q] :=
      (OriginalStage.least_at e x q).trans (BoundedRules.first_eval e x q).symm
    rw [hc,hk]
    exact and_congr_right fun hq => hr e x q y hq

theorem trace_code_of_least (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2)
    (hc : ∀ e x q : M, (KleeneComputation.least C).val.Evalb ![e,x,q] ↔ (K).val.Evalb ![e,x,q])
    (hr : ∀ e x q y : M, (K).val.Evalb ![e,x,q] → (R.val.Evalb ![q,y] ↔ (U₀).val.Evalb ![q,y]))
    (e x t : M) :
    (KleeneComputation.traceCode C (OriginalStage.reader R) P).val.Evalb ![e,x,t] ↔ trace.val.Evalb ![e,x,t] := by
  simp only [trace,KleeneComputation.traceCode_eval]
  refine exists_congr fun h => exists_congr fun y => and_congr_right fun _ => ?_
  have hk := (OriginalStage.least_at e x h).trans (BoundedRules.first_eval e x h).symm
  rw [KleeneComputation.trace_eval,KleeneComputation.trace_eval,hc,hk]
  exact and_congr_right fun hh => hr e x h y hh

theorem presentation_at (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2) (e x y : M) :
    (presentation C R).val.Evalb ![e,x,y] ↔ (KleeneComputation.graph C (OriginalStage.reader R)).val.Evalb ![e,x,y] := by
  have hp := KleeneComputation.traceCodeGraph_PA C (OriginalStage.reader R) P CertificateParameters.nativePair_PA
  have hm := consequence_iff.mp (Theory.Proof.sound hp) M inferInstance
  have h : ∀ i u v : M, (KleeneComputation.graph C (OriginalStage.reader R)).val.Evalb ![i,u,v] ↔
      (presentation C R).val.Evalb ![i,u,v] := by
    simpa [models_iff,KleeneComputation.traceCodeGraphSentence,presentation,ChosenTrace.byTrace] using hm
  exact (h e x y).symm

private theorem two_facts_omit_one (x : M) :
    ¬ computationGraph.val.Evalb ![GroundSection.twoFacts x 0 1,x,1] := by
  intro hg
  have hy := ((GroundSection.graph_iff_two_facts x 0 1 x 1).mp hg).2
  exact _root_.one_ne_zero (hy.trans (min_eq_left ((_root_.zero_lt_one : (0:M)<1).le)))

theorem least_df13 (e x q : M) : (KleeneComputation.least BoundedRules.acceptedTest).val.Evalb ![e,x,q] ↔
    (K).val.Evalb ![e,x,q] := by
  simp only [KleeneComputation.least_eval,BoundedRules.accepted_eval,BoundedRules.first_eval,firstAccepted]

/-- In the system with the two ground facts at `x`, the deduction of output one
passes Df13. The least deduction gives output zero. -/
theorem raw_second_deduction (x : M) :
    BoundedRules.acceptedTest.val.Evalb ![GroundSection.twoFacts x 0 1,x,GroundSection.program x 1] ∧
    ¬ (K).val.Evalb ![GroundSection.twoFacts x 0 1,x,GroundSection.program x 1] := by
  obtain ⟨ha,ho⟩ := GroundSection.raw_row x 0 1 1 (.inr rfl)
  refine ⟨(BoundedRules.accepted_eval _ _ _).mpr ha,?_⟩
  intro hk
  exact two_facts_omit_one x ((computationGraph_eval _ _ _).mpr
    ⟨_,(BoundedRules.first_eval _ _ _).mp hk,ho⟩)

theorem raw_existential_output (x : M) :
    (∃ q : M, BoundedRules.acceptedTest.val.Evalb ![GroundSection.twoFacts x 0 1,x,q] ∧
      BoundedRules.outputNumeral.val.Evalb ![q,1]) ∧
    ¬ graph.val.Evalb ![GroundSection.twoFacts x 0 1,x,1] := by
  obtain ⟨ha,ho⟩ := GroundSection.raw_row x 0 1 1 (.inr rfl)
  refine ⟨⟨_,(BoundedRules.accepted_eval _ _ _).mpr ha,?_⟩,fun hg => two_facts_omit_one x ((graph_at _ _ _).mp hg)⟩
  exact (BoundedRules.outputNumeral_eval _ _).mpr ((principalConclusion_output ha.2 1).mp ho)

/-- The second deduction is itself least in the singleton system for output one.
The total reader therefore still returns one on this certificate. -/
theorem raw_existential_total_output (x : M) :
    (∃ q : M, BoundedRules.acceptedTest.val.Evalb ![GroundSection.twoFacts x 0 1,x,q] ∧
      (U₀).val.Evalb ![q,1]) ∧ ¬ graph.val.Evalb ![GroundSection.twoFacts x 0 1,x,1] := by
  obtain ⟨ha,ho⟩ := GroundSection.raw_row x 0 1 1 (.inr rfl)
  exact ⟨⟨_,(BoundedRules.accepted_eval _ _ _).mpr ha,
    (BoundedValidity.output_at (GroundSection.least_computation x 1) 1).mpr ho⟩,
    (raw_existential_output x).2⟩

end Models

/-- Any two computations for a program on one input have the same output. -/
def deterministicOutputs (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2) : ArithmeticSentence :=
  “∀ e x q r y z, !C.val e x q → !C.val e x r → !R.val q y → !R.val r z → y = z”

private theorem prove_determinism (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2)
    (det : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e x q r y z : M),
      C.val.Evalb ![e,x,q] → C.val.Evalb ![e,x,r] → R.val.Evalb ![q,y] → R.val.Evalb ![r,z] → y=z) :
    𝗣𝗔 ⊢ deterministicOutputs C R := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,deterministicOutputs] using det M

theorem deterministic_outputs_PA : 𝗣𝗔 ⊢ deterministicOutputs K U₀ := by
  apply prove_determinism
  intro M _ _ e x q r y z hq hr hy hz
  have same := firstAccepted_unique ((BoundedRules.first_eval e x q).mp hq) ((BoundedRules.first_eval e x r).mp hr)
  subst r
  exact (BoundedValidity.output_unique q).unique hy hz

def existentialGraphLaw (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2) (G : 𝚺₁.Semisentence 3) :
    ArithmeticSentence := “∀ e x y, !G.val e x y ↔ ∃ q, !C.val e x q ∧ !R.val q y”

private theorem refute_existential_law (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2)
    (B : 𝚺₁.Semisentence 3) (counterexample : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔],
      ¬∀ e x y : M, B.val.Evalb ![e,x,y] ↔ ∃ q : M, C.val.Evalb ![e,x,q] ∧ R.val.Evalb ![q,y]) :
    𝗣𝗔 ⊢ ∼(existentialGraphLaw C R B) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,existentialGraphLaw] using counterexample M

theorem raw_existential_law_fails_PA : 𝗣𝗔 ⊢ ∼(existentialGraphLaw BoundedRules.acceptedTest U₀ graph) := by
  apply refute_existential_law
  intro M _ _ law
  obtain ⟨hq,hg⟩ := raw_existential_total_output (0:M)
  exact hg ((law _ 0 1).mpr hq)

def sameStages (S T : 𝚺₁.Semisentence 4) : ArithmeticSentence :=
  “∀ e x h o, !S.val e x h o ↔ !T.val e x h o”

/-- Searching every Df13 deduction and reading the numeral on its right gives
the original stage and output at the minimum. -/
theorem df13_least_PA :
    𝗣𝗔 ⊢ leastPresentationLaws BoundedRules.acceptedTest BoundedRules.outputNumeral := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have outputs (e x q y : M) (hq : (K).val.Evalb ![e,x,q]) :
      BoundedRules.outputNumeral.val.Evalb ![q,y] ↔ (U₀).val.Evalb ![q,y] := by
    have hk := (BoundedRules.first_eval _ _ _).mp hq
    exact (BoundedRules.output_at hk y).trans (BoundedValidity.output_at hk y).symm
  simpa [models_iff,leastPresentationLaws] using And.intro (least_df13 (M := M)) outputs

theorem df13_total_reader_PA : 𝗣𝗔 ⊢ leastPresentationLaws BoundedRules.acceptedTest U₀ := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have reader (e x q y : M) (_ : (K).val.Evalb ![e,x,q]) :
      (U₀).val.Evalb ![q,y] ↔ (U₀).val.Evalb ![q,y] := Iff.rfl
  simpa [models_iff,leastPresentationLaws] using And.intro (least_df13 (M := M)) reader

theorem stages_of_least_PA (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2)
    (hp : 𝗣𝗔 ⊢ leastPresentationLaws C R) :
    𝗣𝗔 ⊢ sameStages (KleeneComputation.stage C (OriginalStage.reader R)) stage := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have hm := consequence_iff.mp (Theory.Proof.sound hp) M inferInstance
  obtain ⟨hc,hr⟩ : (∀ e x q : M, (KleeneComputation.least C).val.Evalb ![e,x,q] ↔ (K).val.Evalb ![e,x,q]) ∧
      ∀ e x q y : M, (K).val.Evalb ![e,x,q] → (R.val.Evalb ![q,y] ↔ (U₀).val.Evalb ![q,y]) := by
    simpa [models_iff,leastPresentationLaws] using hm
  simpa [models_iff,sameStages] using stage_of_least C R hc hr

theorem agreement_of_least_presentation (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2)
    (hp : 𝗣𝗔 ⊢ leastPresentationLaws C R) : 𝗣𝗔 ⊢ ChosenTrace.agreement (presentation C R) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have hm := consequence_iff.mp (Theory.Proof.sound hp) M inferInstance
  obtain ⟨hc,hr⟩ : (∀ e x q : M, (KleeneComputation.least C).val.Evalb ![e,x,q] ↔ (K).val.Evalb ![e,x,q]) ∧
      ∀ e x q y : M, (K).val.Evalb ![e,x,q] → (R.val.Evalb ![q,y] ↔ (U₀).val.Evalb ![q,y]) := by
    simpa [models_iff,leastPresentationLaws] using hm
  have eqGraph (e x y : M) : (presentation C R).val.Evalb ![e,x,y] ↔ graph.val.Evalb ![e,x,y] := by
    simp [presentation,graph,OriginalStage.family,ChosenTrace.byTrace,trace_code_of_least C R hc hr]
  simpa [models_iff,ChosenTrace.agreement] using
    (fun e x y : M => (eqGraph e x y).trans (graph_at e x y))

theorem least_of_presentation (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2)
    (hp : 𝗣𝗔 ⊢ presentationLaws C R) : 𝗣𝗔 ⊢ leastPresentationLaws C R := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have hm := consequence_iff.mp (Theory.Proof.sound hp) M inferInstance
  obtain ⟨hc,hr⟩ : (∀ e x q : M, C.val.Evalb ![e,x,q] ↔ (K).val.Evalb ![e,x,q]) ∧
      ∀ e x q y : M, (K).val.Evalb ![e,x,q] → (R.val.Evalb ![q,y] ↔ (U₀).val.Evalb ![q,y]) := by
    simpa [models_iff,presentationLaws] using hm
  have hl (e x q : M) : (KleeneComputation.least C).val.Evalb ![e,x,q] ↔ firstAccepted e x q := by
    simpa only [KleeneComputation.least_eval,hc] using OriginalStage.least_at e x q
  simpa [models_iff,leastPresentationLaws] using
    And.intro (fun e x q : M => (hl e x q).trans (BoundedRules.first_eval e x q).symm) hr

theorem agreement_of_presentation (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2)
    (hp : 𝗣𝗔 ⊢ presentationLaws C R) : 𝗣𝗔 ⊢ ChosenTrace.agreement (presentation C R) :=
  agreement_of_least_presentation C R (least_of_presentation C R hp)

/-- A bounded test binumerates `K` on all standard triples, yet for every standard index `i`,
PA fails to prove that the corresponding section at `i` is total and single-valued. -/
theorem binumeration_without_section :
    ∃ C : 𝚺₀.Semisentence 3, NumberingRepresentationObstruction.binumerates C K ∧
      ∀ i : ℕ, 𝗣𝗔 ⊬ NumberingRepresentationObstruction.sectionTotal (presentation C U₀) i := by
  obtain ⟨C,hc,none⟩ := NumberingRepresentationObstruction.exists_binumeration_without_total_section K U₀
  refine ⟨C,hc,fun i total => none i ?_⟩
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h := consequence_iff.mp (Theory.Proof.sound total) M inferInstance
  have htotal : ∀ x : M, ∃! y : M, (presentation C U₀).val.Evalb ![(i:M),x,y] := by
    simpa [models_iff,NumberingRepresentationObstruction.sectionTotal,numeral_eq_natCast_app] using h
  have result : ∀ x : M, ∃! y : M, (KleeneComputation.graph C (OriginalStage.reader U₀)).val.Evalb ![(i:M),x,y] := by
    simpa only [presentation_at] using htotal
  simpa [models_iff,NumberingRepresentationObstruction.sectionTotal,numeral_eq_natCast_app] using result

/-- A test can agree with Kleene's predicate at every standard triple while
PA fails to prove agreement of the least computations, even with the same reader. -/
theorem binumeration_without_least_laws :
    ∃ C : 𝚺₀.Semisentence 3, NumberingRepresentationObstruction.binumerates C K ∧
      𝗣𝗔 ⊬ leastPresentationLaws C U₀ := by
  obtain ⟨C, numerals, noSection⟩ := binumeration_without_section
  refine ⟨C, numerals, fun laws => noSection (PrintedEvaluation.sectionIndex 0) ?_⟩
  have agreement := agreement_of_least_presentation C U₀ laws
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have total (x : M) : ∃! y : M,
      (presentation C U₀).val.Evalb ![(PrintedEvaluation.sectionIndex 0 : M), x, y] := by
    have atIndex (y : M) : (presentation C U₀).val.Evalb ![(PrintedEvaluation.sectionIndex 0 : M), x, y] ↔
        y = EquationalParameters.specialize ((0 : ℕ) : M) x :=
      (ChosenTrace.agreement_at (presentation C U₀) agreement _ x y).trans
        (PrintedEvaluation.fixedSection_eval 0 x y)
    exact ⟨_, (atIndex _).mpr rfl, fun y hy => (atIndex y).mp hy⟩
  simpa [models_iff, NumberingRepresentationObstruction.sectionTotal, numeral_eq_natCast_app] using total

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalTrace
