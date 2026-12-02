/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneIndexedTheories
public import CategoricalEssentialIncompleteness.V46CertificateIndependentSentences
public import CategoricalEssentialIncompleteness.V46PrimitiveRecursiveTags

/-! # Independent sentences for translated program domains

Theorem 8.6 uses a standard program index to select additional arithmetic axioms. In the
category presented by computation histories, a primitive-recursive translation of these
indices gives a total morphism of the parameter object. Composing with the sentence morphism
gives one assignment for the original indices. A finite proof from either presentation of
the same axiom set is a proof from the other.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory
open FailureOfComposition FailureOfComposition.ProofSearch FailureOfComposition.ProgramGraph
open FailureOfComposition.TypedProgramCategory FailureOfComposition.TypedRecursionCategory
open FailureOfComposition.TypedNearProduct
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.KleeneIndexedTheories
open NamedArithmeticSignature
open PrimitiveRecursiveTags (Code interpret interpret_nat exists_code_primrec)

private def readGraph (c : Code) : Graph :=
  let A := c.graph
  .mkSigma “x y. !A.val y x”

private theorem readGraph_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (c : Code) (x y : M) : (readGraph c).val.Evalb ![x, y] ↔ y = interpret c x := by
  simp [readGraph]

private theorem readGraph_functional (c : Code) : 𝗣𝗔 ⊢ functionalSentence (readGraph c) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff, functionalSentence_eval, readGraph_eval]

private def program (c : Code) : omegaObject 𝗣𝗔 ⟶ omegaObject 𝗣𝗔 :=
  ParameterizedProgramSpecialization.program (SyntacticSearch.searchIndex (readGraph c))

private theorem program_relation {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (c : Code) (x y : M) : SyntacticModel.programRelation 𝗣𝗔 M (program c).val x y ↔
      y = interpret c x :=
  (ParameterizedProgramSpecialization.program_relation _ x y).trans
    ((CertificateParameters.search_graph (readGraph c) (readGraph_functional c) x y).trans
      (readGraph_eval c x y))

private theorem program_total (c : Code) : isTotal (program c) := by
  apply (arrowOfIndex_isTotal_iff_proves_typedTotality 𝗣𝗔 .omega .omega _).mpr
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff, typedTotalitySentence_eval]
  intro x _
  refine ⟨interpret c x, ?_⟩
  have h := (program_relation c x (interpret c x)).mpr rfl
  change SyntacticModel.programRelation 𝗣𝗔 M (arrowOfIndex 𝗣𝗔 .omega .omega
    (SyntacticSearch.searchIndex (readGraph c))).val x (interpret c x) at h
  rw [arrowOfIndex_val, SyntacticModel.programRelation_class] at h
  exact h

local notation "E" => ArithmeticIndexedAxioms.parameter
local notation "S" => ArithmeticIndexedAxioms.sentence
local notation "F" => PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 ℕ
local notation "pt" => NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ

theorem parameter_morphism {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ k : E ⟶ E, ∀ e : ℕ, (F).map k (pt e) = pt (f e) := by
  obtain ⟨c, hc⟩ := exists_code_primrec hf
  refine ⟨ArithmeticUniformSearch.totalEndomorphism (program c) (program_total c), ?_⟩
  intro e
  apply ArithmeticUniformSearch.totalEndomorphism_value ℕ (program c) (program_total c)
  apply (ArithmeticDiagonalCodes.mem_model_relation ℕ (program c) e (f e)).mpr
  apply (program_relation c e (f e)).mpr
  rw [interpret_nat, hc]

def sentenceNumber (e : ℕ) : ℕ :=
  NamedArithmeticFixedSubstitution.value CertificateIndependentSentences.namedAlpha
    (CertificateParameters.specialize CertificateIndependentSentences.searchIndex e)

theorem sentenceNumber_primrec : Primrec sentenceNumber :=
  (NamedArithmeticFixedSubstitution.value_primrec CertificateIndependentSentences.namedAlpha).comp
    (CertificateParameters.specialize_primrec.comp (Primrec.const _) Primrec.id)

def independentAt (A : SyntacticPredicates.Carrier) (z : ℕ) : Prop :=
  ∃ φ : Formula, φ.freeVariables = [] ∧ formulaCode φ = z ∧
    ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound A φ ∧
    ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound A (.neg φ)

/-- Translation changes the index enumerating the added axioms. Derivations on both sides
use the same named sentence and its negation. -/
theorem translated_sentences {G : 𝚺₁.Semisentence 3} {f : ℕ → ℕ} (hf : Primrec f)
    (domains : ∀ e z : ℕ, (∃ y : ℕ, G.val.Evalb ![e, z, y]) ↔
      ∃ y : ℕ, UniformTrace.graph.val.Evalb ![f e, z, y]) :
    ∃ q : E ⟶ S, (∀ e : ℕ, ((F).map q (pt e)).val.val = sentenceNumber (f e)) ∧
      ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system (axioms G e)) →
        independentAt (axioms G e) ((F).map q (pt e)).val.val := by
  obtain ⟨k, hk⟩ := parameter_morphism hf
  obtain ⟨q, hq, hi⟩ := CertificateIndependentSentences.independent_sentences
  have value (e : ℕ) : ((F).map (k ≫ q) (pt e)).val.val = sentenceNumber (f e) := by
    rw [Functor.map_comp_apply, hk]
    exact hq (f e)
  refine ⟨k ≫ q, value, ?_⟩
  intro e hc
  have hA := axioms_agree (domains e)
  obtain ⟨hs, hw, hp, hn⟩ := hi (f e) ((consistent_iff hA).mp hc)
  refine ⟨_, hs, hw.trans ((hq (f e)).trans (value e).symm), ?_, ?_⟩
  · exact fun h => hp ((derives_iff hA _).mp h)
  · exact fun h => hn ((derives_iff hA _).mp h)

theorem equational_sentences :
    ∃ q : E ⟶ S, (∀ e : ℕ, ((F).map q (pt e)).val.val =
        sentenceNumber (KleeneEquational.Arithmetization.compile e)) ∧
      ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system
        (axioms KleeneEquational.Arithmetization.graph e)) →
        independentAt (axioms KleeneEquational.Arithmetization.graph e)
          ((F).map q (pt e)).val.val :=
  translated_sentences KleeneEquational.Arithmetization.compile_primrec
    (fun e x => exists_congr fun y => (KleeneEquational.Arithmetization.compile_eval e x y).symm)

theorem bounded_sentences (K : 𝚺₀.Semisentence 3) (U : Graph) (hU : 𝗣𝗔 ⊢ functionalSentence U) :
    ∃ q : E ⟶ S, (∀ e : ℕ, ((F).map q (pt e)).val.val =
        sentenceNumber (KleeneComputation.historyIndex K U e)) ∧
      ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system
        (axioms (KleeneComputation.graph K U) e)) →
        independentAt (axioms (KleeneComputation.graph K U) e) ((F).map q (pt e)).val.val :=
  translated_sentences (KleeneComputation.historyIndex_primrec K U)
    (fun e x => exists_congr fun y => (KleeneComputation.historyIndex_graph K U hU e x y).symm)

end CategoricalEssentialIncompleteness.V46.KleeneIndexedTheories
