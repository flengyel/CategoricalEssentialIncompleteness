/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneOriginalStage
public import CategoricalEssentialIncompleteness.V46KleeneBoundedValidity
public import CategoricalEssentialIncompleteness.V46KleeneSourceTraceComposition

/-! # Evaluation from bounded formulas on the original deduction

The computation predicate of §6 tests the original least deduction. Its
reader uses the zero default of Montagna, Note 1. The trace stores that
deduction and its output in the program pairing. The parameter equations use
this same evaluation formula.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalTrace
open KleeneEquational.Arithmetic
open KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch
local notation "K" => BoundedRules.firstTest
local notation "U" => BoundedValidity.output
local notation "P" => CertificateParameters.nativePair

abbrev stage := KleeneComputation.stage K (OriginalStage.reader U)
abbrev trace := KleeneComputation.traceCode K (OriginalStage.reader U) P
def graph : 𝚺₁.Semisentence 3 := OriginalStage.family U

def traceLaws (S : 𝚺₁.Semisentence 4) (R G : 𝚺₁.Semisentence 3)
    (F : 𝚺₀.Semisentence 3) (O : 𝚺₀.Semisentence 2) : ArithmeticSentence :=
  “(∀ e x h, ∃! v, !S.val e x h v) ∧
    (∀ e x h y t, !pairDef.val t h y → (!R.val e x t ↔ (!F.val e x h ∧ !O.val h y))) ∧
    ∀ e x y, !G.val e x y ↔ ∃ h, !F.val e x h ∧ !O.val h y”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem reads_output : OriginalStage.reads U M :=
  fun _ _ _ y h => BoundedValidity.output_at h y

theorem trace_at (e x h y : M) : trace.val.Evalb ![e,x,⟪h,y⟫] ↔
    firstAccepted e x h ∧ rawOutputGraph.val.Evalb ![h,y] :=
  (OriginalStage.pair_at U reads_output e x _).trans (deductionTrace_at e x h y)

theorem graph_at (e x y : M) : graph.val.Evalb ![e,x,y] ↔ computationGraph.val.Evalb ![e,x,y] :=
  OriginalStage.family_at U reads_output e x y

theorem passing_at (e x y : M) : graph.val.Evalb ![e,x,y] ↔
    ∃ h : M, (K).val.Evalb ![e,x,h] ∧ (U).val.Evalb ![h,y] :=
  OriginalStage.passing_code U reads_output e x y

theorem forward_trace (e x h y : M) :
    UniformTrace.graph.val.Evalb ![historyIndex deductionTrace e,x,⟪h,y⟫] ↔ trace.val.Evalb ![e,x,⟪h,y⟫] :=
  (history_outputs_first_deduction e x h y).trans (trace_at e x h y).symm

theorem forward_graph (e x y : M) :
    UniformTrace.graph.val.Evalb ![historyIndex computationGraph e,x,y] ↔ graph.val.Evalb ![e,x,y] :=
  (EquationalParameters.forward_at e x y).trans (graph_at e x y).symm

theorem reverse_graph (i x y : M) :
    graph.val.Evalb ![EquationalParameters.reverseIndex i,x,y] ↔ UniformTrace.graph.val.Evalb ![i,x,y] :=
  (graph_at _ x y).trans (EquationalParameters.reverse_at i x y)

theorem composition_trace (f e x w : M) :
    SourceTraceComposition.pairTest.sigma.val.Evalb ![f,e,x,w] ↔
      trace.val.Evalb ![e,x,π₁ w] ∧ trace.val.Evalb ![f,π₂ (π₁ w),π₂ w] := by
  rw [SourceTraceComposition.pair_sigma,SourceTraceComposition.pairPasses]
  exact and_congr (OriginalStage.pair_at U reads_output _ _ _).symm
    (OriginalStage.pair_at U reads_output _ _ _).symm

end Models

theorem stages_PA : 𝗣𝗔 ⊢ traceLaws stage trace graph K U := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have total (e x h : M) : ∃! o : M, stage.val.Evalb ![e,x,h,o] := by
    simpa only [OriginalStage.stage_at U (reads_output (M:=M))] using stageGraph_unique e x h
  have coordinates (e x h y t : M) (hp : t=⟪h,y⟫) :
      trace.val.Evalb ![e,x,t] ↔ (K).val.Evalb ![e,x,h] ∧ (U).val.Evalb ![h,y] := by
    subst t
    rw [trace_at,BoundedRules.first_eval]
    exact and_congr_right fun hk => (BoundedValidity.output_at hk y).symm
  simpa [models_iff,traceLaws] using And.intro total (And.intro coordinates (passing_at (M:=M)))

theorem agreement_PA : 𝗣𝗔 ⊢ ChosenTrace.agreement graph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,ChosenTrace.agreement] using graph_at (M:=M)

theorem forward_trace_PA : 𝗣𝗔 ⊢ compilationSentence (historyIndexGraph deductionTrace) trace := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,compilationSentence]
  rintro e _ x t rfl
  obtain ⟨h,y,rfl⟩ : ∃ h y : M, t=⟪h,y⟫ := ⟨π₁ t,π₂ t,(pair_unpair t).symm⟩
  exact forward_trace e x h y

theorem forward_graph_PA : 𝗣𝗔 ⊢ compilationSentence (historyIndexGraph computationGraph) graph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,compilationSentence]
  rintro e _ x y rfl
  exact forward_graph e x y

theorem reverse_graph_PA : 𝗣𝗔 ⊢
    “(∀ i, ∃! j, !HistoryChecker.translationGraph.val j i) ∧
      ∀ i j x y, !HistoryChecker.translationGraph.val j i →
        (!graph.val j x y ↔ !UniformTrace.graph.val i x y)” := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,EquationalParameters.translationGraph_eval]
  rintro i _ x y rfl
  exact reverse_graph i x y

theorem evaluation_PA : 𝗣𝗔 ⊢ TranslatedEvaluation.evaluationLaws ExponentialPairing.graph graph
    EquationalParameters.specializationGraph PrintedEvaluation.compositionGraph PrintedEvaluation.universalIndex :=
  ChosenTrace.evaluation_PA graph agreement_PA

theorem fixed_section_PA (e : ℕ) : 𝗣𝗔 ⊢ TranslatedEvaluation.fixedSectionLaws graph
    EquationalParameters.specializationGraph (PrintedEvaluation.sectionIndex e) e :=
  ChosenTrace.fixed_section_PA graph agreement_PA e

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalTrace
