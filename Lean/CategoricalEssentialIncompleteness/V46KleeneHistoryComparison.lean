/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneLeastComputation

/-! # Compiling least-computation traces to computation histories

The fixed search program simulates the given bounded computation predicate.
Specializing this one program at an internal index yields an index in the
history evaluator. The stage numbers of the two evaluators may differ. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch FailureOfComposition.ConcreteEvaluator
open FailureOfComposition.CodedObjectMembership
namespace CategoricalEssentialIncompleteness.V46.KleeneComputation

variable (K : 𝚺₀.Semisentence 3) (U : Graph)

def programGraph : Graph := let G := graph K U
  .mkSigma “p y. ∃ e x, !pairDef.val p e x ∧ !G.val e x y”

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

@[simp] theorem programGraph_eval (e x y : M) : (programGraph K U).val.Evalb ![⟪e,x⟫,y] ↔
    (graph K U).val.Evalb ![e,x,y] := by
  simp [programGraph]

theorem programGraph_functional (hu : 𝗣𝗔 ⊢ functionalSentence U) :
    𝗣𝗔 ⊢ functionalSentence (programGraph K U) := by
  apply complete.{0} 𝗣𝗔
  intro M _ hM
  have hf := consequence_iff.mp (Theory.Proof.sound hu) M hM
  rw [models_iff,functionalSentence_eval] at hf ⊢
  intro p y z
  obtain ⟨e,x,rfl⟩ : ∃ e x : M, p = ⟪e,x⟫ := ⟨π₁ p,π₂ p,(pair_unpair p).symm⟩
  simp only [programGraph_eval,graph_eval,trace_eval]
  rintro ⟨q,hq,hy⟩ ⟨r,hr,hz⟩
  obtain rfl := least_unique K e x q r hq hr
  exact hf _ _ _ hy hz

/-- The same fixed template works for standard and nonstandard index parameters. -/
def historyIndex (e : M) : M := UniformTrace.templateIndex (SyntacticSearch.searchIndex (programGraph K U)) e

def indexGraph : 𝚺₁.Semisentence 2 :=
  UniformTrace.templateIndexGraph (SyntacticSearch.searchIndex (programGraph K U))

@[simp] theorem indexGraph_eval (i e : M) : (indexGraph K U).val.Evalb ![i,e] ↔ i = historyIndex K U e :=
  UniformTrace.templateIndexGraph_eval _ i e

theorem historyIndex_primrec : Primrec (historyIndex K U (M := ℕ)) := UniformTrace.templateIndex_primrec _

theorem historyIndex_graph (hu : 𝗣𝗔 ⊢ functionalSentence U) (e x y : M) :
    UniformTrace.graph.val.Evalb ![historyIndex K U e,x,y] ↔ (graph K U).val.Evalb ![e,x,y] :=
  (UniformTrace.template_search_graph (programGraph K U) (programGraph_functional K U hu) e x y).trans
    (programGraph_eval K U e x y)

theorem trace_comparison (hu : 𝗣𝗔 ⊢ functionalSentence U) (e x y : M) :
    (∃ h : M, (trace K U).val.Evalb ![e,x,h,y]) ↔
      ∃ t : M, UniformTrace.traceFormula.val.Evalb ![historyIndex K U e,x,t] ∧ UniformTrace.out t = y :=
  (graph_eval K U e x y).symm.trans
    ((historyIndex_graph K U hu e x y).symm.trans (UniformTrace.graph_iff_trace _ x y))

def comparisonSentence : ArithmeticSentence :=
  let I := indexGraph K U; let L := trace K U; let H := UniformTrace.traceFormula
  “∀ e, ∃ i, !I.val i e ∧ ∀ x y, ((∃ h, !L.val e x h y) ↔
    ∃ t, !H.val i x t ∧ !pi₂Def.val y t)”

theorem trace_comparison_PA (hu : 𝗣𝗔 ⊢ functionalSentence U) : 𝗣𝗔 ⊢ comparisonSentence K U := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff]
  simpa [comparisonSentence,UniformTrace.out,eq_comm] using trace_comparison K U hu (M := M)

end CategoricalEssentialIncompleteness.V46.KleeneComputation
