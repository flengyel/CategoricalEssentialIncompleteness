/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneDeductionTracePA

/-! # Computation histories for the equational evaluation and its trace

The source of the translation in Section 6.1 uses the literal equational rules.
One history program computes its output. A second returns the first accepted
deduction number together with that output. The translation applies at every
program index in every PA model.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates

def pairedInput (B : 𝚺₁.Semisentence 3) : Graph :=
  .mkSigma “p y. ∃ e x, !pairDef.val p e x ∧ !B.val e x y”

private theorem pairedInput_eval (B : 𝚺₁.Semisentence 3)
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e x y : M) :
    (pairedInput B).val.Evalb ![⟪e,x⟫,y] ↔ B.val.Evalb ![e,x,y] := by
  simp [pairedInput]

private theorem pairedInput_functional (B : 𝚺₁.Semisentence 3)
    (hf : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {e x y v : M},
       B.val.Evalb ![e,x,y] → B.val.Evalb ![e,x,v] → y=v) : 𝗣𝗔 ⊢ functionalSentence (pairedInput B) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro p y v
  obtain ⟨e,x,rfl⟩ : ∃ e x : M, p=⟪e,x⟫ := ⟨π₁ p,π₂ p,(pair_unpair p).symm⟩
  exact fun hy hv => hf ((pairedInput_eval B e x y).mp hy) ((pairedInput_eval B e x v).mp hv)

/-- The index of the history program computing a section of the given family of graphs. -/
def historyIndex (B : 𝚺₁.Semisentence 3) {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e : M) : M :=
  UniformTrace.templateIndex (SyntacticSearch.searchIndex (pairedInput B)) e

def historyIndexGraph (B : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 2 :=
  UniformTrace.templateIndexGraph (SyntacticSearch.searchIndex (pairedInput B))

theorem historyIndex_primrec (B : 𝚺₁.Semisentence 3) : Primrec (historyIndex B (M:=ℕ)) :=
  UniformTrace.templateIndex_primrec _

@[simp] theorem historyIndexGraph_eval (B : 𝚺₁.Semisentence 3)
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (i e : M) :
    (historyIndexGraph B).val.Evalb ![i,e] ↔ i=historyIndex B e :=
  UniformTrace.templateIndexGraph_eval _ i e

private theorem historyIndex_eval (B : 𝚺₁.Semisentence 3) (hf : 𝗣𝗔 ⊢ functionalSentence (pairedInput B))
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e x y : M) :
    UniformTrace.graph.val.Evalb ![historyIndex B e,x,y] ↔ B.val.Evalb ![e,x,y] :=
  (UniformTrace.template_search_graph (pairedInput B) hf e x y).trans (pairedInput_eval B e x y)

/-- The compiled program at parameter `e` takes exactly the inputs of the
given functional family, including after a change in the coding of inputs. -/
theorem historyIndex_fiber (B : 𝚺₁.Semisentence 3)
    (hf : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {e x y v : M},
      B.val.Evalb ![e,x,y] → B.val.Evalb ![e,x,v] → y = v)
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e x y : M) :
    UniformTrace.graph.val.Evalb ![historyIndex B e,x,y] ↔ B.val.Evalb ![e,x,y] :=
  historyIndex_eval B (pairedInput_functional B hf) e x y

def compilationSentence (C : 𝚺₁.Semisentence 2) (B : 𝚺₁.Semisentence 3) : ArithmeticSentence := let H := UniformTrace.graph
  “(∀ e, ∃! i, !C.val i e) ∧ ∀ e i x y, !C.val i e → (!H.val i x y ↔ !B.val e x y)”

private theorem compilation_PA (B : 𝚺₁.Semisentence 3) (hf : 𝗣𝗔 ⊢ functionalSentence (pairedInput B)) :
    𝗣𝗔 ⊢ compilationSentence (historyIndexGraph B) B := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,compilationSentence]
  rintro e _ x y rfl
  exact historyIndex_eval B hf e x y

theorem output_compilation_PA : 𝗣𝗔 ⊢ compilationSentence (historyIndexGraph computationGraph) computationGraph :=
  compilation_PA computationGraph (pairedInput_functional computationGraph computation_functional)

/-- The trace uses the pairing with projections used by the history evaluator. -/
abbrev deductionTrace := pairedTrace CertificateParameters.nativePair

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem deductionTrace_at (e x h y : M) :
    deductionTrace.val.Evalb ![e,x,⟪h,y⟫] ↔ firstAccepted e x h ∧ Arithmetic.rawOutputGraph.val.Evalb ![h,y] := by
  rw [deductionTrace,pairedTrace_eval]
  simp [CertificateParameters.nativePair,firstStage_eval]

theorem deductionTrace_functional {e x t t' : M} (ht : deductionTrace.val.Evalb ![e,x,t])
    (ht' : deductionTrace.val.Evalb ![e,x,t']) : t=t' := by
  obtain ⟨q,y,rfl⟩ : ∃ q y : M, t=⟪q,y⟫ := ⟨π₁ t,π₂ t,(pair_unpair t).symm⟩
  obtain ⟨r,v,rfl⟩ : ∃ r v : M, t'=⟪r,v⟫ := ⟨π₁ t',π₂ t',(pair_unpair t').symm⟩
  obtain ⟨hq,hy⟩ := (deductionTrace_at _ _ _ _).mp ht
  obtain ⟨hr,hv⟩ := (deductionTrace_at _ _ _ _).mp ht'
  obtain rfl := firstAccepted_unique hq hr
  obtain rfl := (Arithmetic.output_existsUnique q).unique hy hv
  rfl

end Models

theorem trace_compilation_PA : 𝗣𝗔 ⊢ compilationSentence (historyIndexGraph deductionTrace) deductionTrace :=
  compilation_PA deductionTrace (pairedInput_functional deductionTrace deductionTrace_functional)

/-- The output of the compiled program records the original first successful stage and its value. -/
theorem history_outputs_first_deduction {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e x h y : M) :
    UniformTrace.graph.val.Evalb ![historyIndex deductionTrace e,x,⟪h,y⟫] ↔
      firstAccepted e x h ∧ Arithmetic.rawOutputGraph.val.Evalb ![h,y] :=
  (historyIndex_eval deductionTrace (pairedInput_functional deductionTrace deductionTrace_functional) e x _).trans
    (deductionTrace_at e x h y)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
