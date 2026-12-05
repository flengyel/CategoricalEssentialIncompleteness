/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46UniformTracePrimitiveCoding
public import CategoricalEssentialIncompleteness.V46UniformTraceSpecializers
public import CategoricalEssentialIncompleteness.V46UniformTraceComparison

/-! # Arithmetized evaluation in Lemma 6.1 -/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

namespace CategoricalEssentialIncompleteness.V46.UniformTrace

/-- The trace test, the output projection, and the index functions for specialization
and composition are primitive recursive. PA proves the corresponding graph
equations and the functionality of the universal computation graph. -/
theorem arithmetized_evaluation :
    Nat.Primrec (fun n : ℕ =>
      traceCheck n.unpair.1 n.unpair.2.unpair.1 n.unpair.2.unpair.2) ∧
    PrimrecPred (fun p : ℕ × ℕ × ℕ => traceFormula.val.Evalb ![p.1,p.2.1,p.2.2]) ∧
    Nat.Primrec (out : ℕ → ℕ) ∧
    (𝗣𝗔 ⊢ traceProgramComparisonSentence) ∧
    (𝗣𝗔 ⊢ primitiveTraceGraphSentence) ∧
    (𝗣𝗔 ⊢ traceProgramTotalitySentence) ∧
    (𝗣𝗔 ⊢ functionalitySentence) ∧
    (𝗣𝗔 ⊢ universalSentence) ∧
    Nat.Primrec (Nat.unpaired (specialize : ℕ → ℕ → ℕ)) ∧
    Nat.Primrec (Nat.unpaired (compose : ℕ → ℕ → ℕ)) ∧
    (𝗣𝗔 ⊢ buildersTotalitySentence) ∧
    (𝗣𝗔 ⊢ specializationSentence) ∧
    (𝗣𝗔 ⊢ compositionSentence) ∧
    (∀ e : ℕ, (𝗣𝗔 ⊢ specializerSectionSentence e) ∧
      (𝗣𝗔 ⊢ specializerSectionTotalitySentence e)) := by
  exact ⟨traceCheck_natPrimrec, trace_primrec, out_natPrimrec,
    traceProgram_comparison_PA, primitive_trace_graph_PA,
    traceProgram_totality_PA, functionality_PA, universal_PA, specialize_natPrimrec,
    compose_natPrimrec, builders_totality_PA, specialization_PA, composition_PA,
    fun e => ⟨specializerSection_PA e, specializerSection_totality_PA e⟩⟩

end CategoricalEssentialIncompleteness.V46.UniformTrace
