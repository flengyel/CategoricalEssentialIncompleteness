/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneChosenTraceSentences
public import FailureOfComposition.ConcreteIndexObstruction

/-! # Pointwise provable equality of equational programs in Section 6.1

Corollary 2 of *Pointwise provable equality and the failure of composition*
applies to the chosen trace formula. Its index operation is the composition
of Lemma 6.1 and its numerical evaluation reads the least successful deduction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
open FailureOfComposition.UniformIndexQuotient CategoricalRiceShapiro.PartialRecursive
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.ChosenTrace
open KleeneComputation

def deductionValue (e x : ℕ) : Part ℕ where
  Dom := ∃ w, leastDeduction e x w
  get h := rawOutput (Classical.choose h)

theorem deductionValue_mem (e x y : ℕ) : y ∈ deductionValue e x ↔ evaluation e x y := by
  change (∃ h : ∃ w, leastDeduction e x w, rawOutput (Classical.choose h) = y) ↔ _
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨_, Classical.choose_spec h, hy⟩
  · rintro ⟨w, hw, hy⟩
    have h : ∃ v, leastDeduction e x v := ⟨w, hw⟩
    exact ⟨h, (congrArg rawOutput (leastDeduction_unique (Classical.choose_spec h) hw)).trans hy⟩

theorem section_eval (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B) (e : ℕ)
    {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x y : M) :
    (programSection B e).val.Evalb ![x,y] ↔ computationGraph.val.Evalb ![(e:M),x,y] := by
  simpa [programSection,numeral_eq_natCast_app] using agreement_at B hb (e:M) x y

theorem section_uniform (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B) (e : ℕ) :
    Uniform 𝗣𝗔 (programSection B e) (ProgramClasses.nativeGraph e) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff, uniformSentence_eval]
  intro x y
  simpa [ProgramClasses.nativeGraph,programSection,numeral_eq_natCast_app] using
    agreement_at B hb (e:M) x y

def arithmetization (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B) :
    ProgramIndices.Arithmetization where
  evaluation := deductionValue
  graph := programSection B
  compIndex := PrintedEvaluation.compose
  compIndex_primrec := PrintedEvaluation.compose_primrec
  adequate e x y := by
    have h : (programSection B e).val.Evalb ![x,y] ↔ computationGraph.val.Evalb ![e,x,y] := by
      simpa only [natCast_nat] using section_eval B hb e (M := ℕ) x y
    exact (h.trans (computationGraph_nat e x y)).trans (deductionValue_mem e x y).symm
  functional e := by
    apply complete.{0} 𝗣𝗔
    intro M _ _
    rw [models_iff, functionalSentence_eval]
    intro x y z hy hz
    exact computation_functional ((section_eval B hb e x y).mp hy) ((section_eval B hb e x z).mp hz)
  composition f e := uniform_trans (section_uniform B hb _) (uniform_trans
    (ProgramClasses.comp_uniform f e)
    (ProgramIndices.uniform_comp (uniform_symm (section_uniform B hb f))
      (uniform_symm (section_uniform B hb e))))
  realization F hF := ⟨EquationalParameters.program F, realization B hb F hF⟩

/-- The relation tests provability separately at each standard input numeral. -/
def pointwiseSetoid (B : 𝚺₁.Semisentence 3) (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] : Setoid ℕ where
  r e f := Pointwise T (programSection B e) (programSection B f)
  iseqv := ⟨fun e => (pointwise_equivalence T).refl (programSection B e),
    fun h => (pointwise_equivalence T).symm h, fun h k => (pointwise_equivalence T).trans h k⟩

theorem pointwise_noncongruence_of_re_theorems (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B)
    (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] [Consistent T] (hT : REPred (TheoremCodes T)) :
    ∃ f i g : ℕ, (pointwiseSetoid B T).r f i ∧
      ¬(pointwiseSetoid B T).r (PrintedEvaluation.compose f g) (PrintedEvaluation.compose i g) := by
  let A := arithmetization B hb
  obtain ⟨f, i, g, hfi, hn⟩ := ProgramIndices.index_noncongruence_of_graph_noncongruence A T
    (graph_noncongruence_of_unprovable_divergence T
      (exists_true_unprovable_divergence_of_theorem_codes T hT))
  exact ⟨f, i, g, (ProgramIndices.pointwiseIndex_iff A T f i).mp hfi,
    fun h => hn ((ProgramIndices.pointwiseIndex_iff A T _ _).mpr h)⟩

theorem pointwise_noncongruence (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B)
    (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] [Consistent T] (hT : REPred (AxiomCodes T)) :
    ∃ f i g : ℕ, (pointwiseSetoid B T).r f i ∧
      ¬(pointwiseSetoid B T).r (PrintedEvaluation.compose f g) (PrintedEvaluation.compose i g) :=
  pointwise_noncongruence_of_re_theorems B hb T (theorem_codes_re_of_axiom_codes T hT)

theorem no_pointwise_composition (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B)
    (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] [Consistent T] (hT : REPred (AxiomCodes T)) :
    ¬∃ C : Quotient (pointwiseSetoid B T) → Quotient (pointwiseSetoid B T) →
        Quotient (pointwiseSetoid B T),
      ∀ f g : ℕ, C (Quotient.mk _ f) (Quotient.mk _ g) =
        Quotient.mk _ (PrintedEvaluation.compose f g) := by
  obtain ⟨f, i, g, hfi, hn⟩ := pointwise_noncongruence B hb T hT
  exact no_quotient_composition_of_noncongruence (pointwiseSetoid B T) _ f i g hfi hn

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.ChosenTrace
