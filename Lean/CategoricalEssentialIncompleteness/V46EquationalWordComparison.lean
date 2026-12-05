/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46EquationalFixedProofSearch

/-! # Diagonal comparison on the arithmetic word sentence object -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory Filter
open FailureOfComposition.TypedProgramCategory FailureOfComposition.TypedRecursionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions

namespace CategoricalEssentialIncompleteness.V46.EquationalWordComparison
open SyntacticPredicates SyntacticLists NamedArithmeticSignature
open KleeneEquational KleeneEquational.PrimeCoordinates KleeneComputation.DiagonalProofBounds
open EquationalSentenceDomains ArithmeticSetModelLaws
local notation "G" => OriginalTrace.graph
variable (d : ℕ) (Γ : Carrier)
local notation "A" => EquationalArithmeticComparison.formulaAxioms Γ
local notation "φ" => namedAlpha G d
local notation "free" => free_variables G d
local notation "Θ" => ArithmeticWordSearch.thetaValue G d
local notation "Neg" => ArithmeticWordSearch.negation
local notation "Prov" => provability Γ
section Models
variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local notation "F" => SyntacticModel.modelRangeFunctor 𝗣𝗔 M
local notation "H" => PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 M
local notation "sΩ" => ArithmeticWordSentences.object
local notation "t" => modelTheory M Γ
local notation "θ" => modelSubstitution M d
local notation "ν" => modelNegation M

theorem positive_pull : Idem.pull (θ) (t) = setIdem {x : M | (Prov).val.Evalb ![(Θ) x]} := by
  unfold modelSubstitution
  rw [pull_some_of_support _ _ _ (model_support M Γ)]
  apply setIdem_congr
  intro x
  rw [substitution_value]

theorem negative_pull : Idem.pull (θ) (Idem.pull (ν) (t)) =
    setIdem {x : M | (Prov).val.Evalb ![Neg ((Θ) x)]} := by
  unfold modelSubstitution modelNegation
  rw [pull_twice_some_of_support _ _ _ _ (model_support M Γ)]
  apply setIdem_congr
  intro x
  rw [negation_value, substitution_value]

theorem same_inputs :
    Idem.pull (ArithmeticLiteralCoordinates.thetaMap M (φ) (free)) (ArithmeticLiteralCoordinates.theory M (A)) =
        Idem.pull (θ) (t) ∧
      Idem.pull (ArithmeticLiteralCoordinates.thetaMap M (φ) (free))
        (Idem.pull (ArithmeticLiteralCoordinates.negationMap M) (ArithmeticLiteralCoordinates.theory M (A))) =
        Idem.pull (θ) (Idem.pull (ν) (t)) := by
  rw [ArithmeticLiteralCoordinates.theta_theory_pull, ArithmeticLiteralCoordinates.theta_refutation_pull,
    positive_pull, negative_pull]
  exact ⟨setIdem_congr (EquationalFixedProofSearch.positive_at d Γ),
    setIdem_congr (EquationalFixedProofSearch.negative_at d Γ)⟩

def DisjointEvidence : Prop := ∀ s : (H).obj (sΩ),
  ¬ ((Prov).val.Evalb ![s.val.val] ∧ (Prov).val.Evalb ![Neg s.val.val])

theorem disjoint_of_native (separate : ∀ w : Obj 𝗣𝗔 M ArithmeticLiteralModel.sentencePredicate,
    ¬ ((ArithmeticLiteralModel.theoremPredicate (A)).val.Evalb ![w.val] ∧
      (ArithmeticLiteralModel.theoremPredicate (A)).val.Evalb ![NamedArithmeticProofSearch.negationWord M w.val])) :
    DisjointEvidence Γ M := by
  let e := ((realization 𝗣𝗔 ⋙ (H)).mapIso ArithmeticWordSentences.sentenceIso).toEquiv
  intro s
  obtain ⟨w, rfl⟩ := e.surjective s
  let w' := ArithmeticLiteralCoordinates.chart M _ w
  change ¬ ((Prov).val.Evalb ![(EquationalSentenceDomains.encode M w).val.val] ∧
    (Prov).val.Evalb ![Neg (EquationalSentenceDomains.encode M w).val.val])
  rw [EquationalSentenceDomains.encode_value]
  have negative := provability_written M Γ ((SyntacticLists.F 𝗣𝗔 M).map ArithmeticLiteralModel.negation w')
  rw [ArithmeticLiteralModel.negation_value, ArithmeticWordSearch.converted_negation] at negative
  exact fun h => separate w' ⟨(provability_written M Γ w').mp h.1, negative.mp h.2⟩

theorem disjoint_domains (sep : DisjointEvidence Γ M) : (t) ⊓ Idem.pull (ν) (t) = ⊥ := by
  apply @consistent_of_support (PartialFun.of ((H).obj (sΩ))) (t)
    (fun s => (Prov).val.Evalb (M := M) ![s.val.val])
    ((H).map ((realization 𝗣𝗔).map EquationalSentenceDomains.negation)) (model_support M Γ)
  intro s
  rw [negation_value]
  exact sep s

variable (hd : 𝗣𝗔 ⊢ diagonalSentence G d)
variable (hPA : ArithmeticNamedAxiomComparison.ExtendsPA (EquationalArithmeticComparison.formulaAxioms Γ))
variable [M ≡ₑ[ℒₒᵣ] ℕ]
include hd hPA in
theorem diagonal_bounds : (F).mapIdem EquationalSignedTheory.evenDomain ≤ Idem.pull (θ) (t) ∧
    (F).mapIdem EquationalSignedTheory.oddDomain ≤ Idem.pull (θ) (Idem.pull (ν) (t)) := by
  obtain ⟨positive, negative⟩ := EquationalArithmeticComparison.diagonal_bounds d hd (A) hPA M
  obtain ⟨ep, en⟩ := same_inputs d Γ M
  exact ⟨positive.trans_eq ep, negative.trans_eq en⟩

include hd hPA in
theorem comparison (sep : DisjointEvidence Γ M) :
    ∃ g : omegaObject 𝗣𝗔 ⟶ omegaObject 𝗣𝗔, isTotal g ∧
      Idem.pull ((F).toFunctor.map g ≫ (θ)) (t) = ⊥ ∧
      Idem.pull ((F).toFunctor.map g ≫ (θ)) (Idem.pull (ν) (t)) = ⊥ ∧ (t) ⊔ Idem.pull (ν) (t) ≠ ⊤ := by
  let l := EquationalFixedProofSearch.lift d Γ
  let s := (F).toFunctor.map l ≫ ((F).comparison (omegaObject 𝗣𝗔) (omegaObject 𝗣𝗔)).inv
  have signed (x : M) : ¬ ((Prov).val.Evalb ![(Θ) x] ∧ (Prov).val.Evalb ![Neg ((Θ) x)]) := by
    have h := sep ((H).map (substitution d) (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 M x))
    rwa [substitution_value] at h
  obtain ⟨hs0, hs1⟩ := EquationalFixedProofSearch.conditional d Γ M signed
  obtain ⟨even, odd⟩ := diagonal_bounds d Γ M hd hPA
  have nonzero : (F).toFunctor.map (𝟙 (omegaObject 𝗣𝗔)) ≠ 0 := by
    rw [(F).toFunctor.map_id]
    intro h
    have h0 := congrFun h (0 : M)
    change Part.some (0 : M) = Part.none at h0
    exact Part.notMem_none 0 (h0 ▸ Part.mem_some 0)
  exact logical_comparison_target (F) SectionMorphism.evaluator SectionMorphism.evaluator_isTuring
    (omegaCoprodIso 𝗣𝗔).symm nonzero (θ) (someMap_total _) (ν) (t) (disjoint_domains Γ M sep)
    even odd s (hs0.trans (negative_pull d Γ M).symm) (hs1.trans (positive_pull d Γ M).symm) l
    (by dsimp only [s]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])

include hd hPA in
theorem interpreted_domains (sep : DisjointEvidence Γ M) :
    let Hset := support (t)
    let Rset := support (Idem.pull (ν) (t))
    Hset ∩ Rset = ∅ ∧ Hset ∪ Rset ⊂ Set.univ := by
  dsimp only
  obtain ⟨_, _, _, _, proper⟩ := comparison d Γ M hd hPA sep
  constructor
  · rw [← support_inf, disjoint_domains Γ M sep, support_bot]
  · apply lt_of_le_of_ne (Set.subset_univ _)
    intro h
    apply proper
    apply support_injective
    rwa [support_sup, support_top]

end Models
variable (hPA : ArithmeticNamedAxiomComparison.ExtendsPA (EquationalArithmeticComparison.formulaAxioms Γ))
variable (hc : Entailment.Consistent
  (ArithmeticNamedProofConnectives.system (EquationalArithmeticComparison.formulaAxioms Γ)))

include hPA hc in
theorem standard_disjoint : DisjointEvidence Γ ℕ :=
  disjoint_of_native Γ ℕ fun w => NamedGammaEvidenceSoundness.standard_sentence_evidence_disjoint (A) hPA hc w.val w.property

include hPA hc in
theorem ultrapower_disjoint {I : Type} (U : Ultrafilter I) : DisjointEvidence Γ (ArithmeticUltrapower.Model U) :=
  disjoint_of_native Γ (ArithmeticUltrapower.Model U) fun w =>
    NamedGammaEvidenceSoundness.ultrapower_sentence_evidence_disjoint (A) hPA hc U w.val w.property

variable (hd : 𝗣𝗔 ⊢ diagonalSentence G d)
include hd hPA hc in
theorem source_noncoverage : theory Γ ⊔ Idem.pull sentenceNegation (theory Γ) ≠ ⊤ := by
  obtain ⟨_, _, _, _, proper⟩ := comparison d Γ ℕ hd hPA (standard_disjoint Γ hPA hc)
  apply source_noncoverage_of_interpretation (ArithmeticDomainExtension.canonicalExtension ℕ)
  rwa [interpreted_theory, interpreted_negation]

include hd hPA hc in
theorem standard_family :
    ∃ g : ProgramClasses.number 𝗣𝗔 ⟶ ProgramClasses.number 𝗣𝗔, isTotal g ∧ ∃ k : ℕ → ℕ,
      (∀ n, k n ∈ (SyntacticModel.modelFunctor 𝗣𝗔 ℕ).map g.hom n) ∧
      (∀ n, ¬ (provability Γ).val.Evalb ![(Θ) (k n)] ∧
        ¬ (provability Γ).val.Evalb ![Neg ((Θ) (k n))]) ∧
      ∀ n : ℕ, let ψ := instanceFormula G d (k n)
        (φ).substitute 0 (numeral (k n)) = some ψ ∧ ψ.freeVariables = [] ∧
        ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (A) ψ ∧
        ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (A) (.neg ψ) := by
  obtain ⟨g, hg, hp, hn, _⟩ := comparison d Γ ℕ hd hPA (standard_disjoint Γ hPA hc)
  rw [Idem.pull_comp] at hp hn
  have ep := hp
  have en := hn
  rw [← (same_inputs d Γ ℕ).1, ← Idem.pull_comp] at ep
  rw [← (same_inputs d Γ ℕ).2, ← Idem.pull_comp] at en
  obtain ⟨k, hk, both⟩ := ArithmeticInternalComparison.undecidable_values (A) (alpha G d).val g hg ep en
  rw [positive_pull] at hp
  rw [negative_pull] at hn
  exact ⟨InducedCategory.homMk g, InducedCategory.hom_ext hg, k, hk,
    fun n => ⟨pull_zero_not_mem _ _ hp n (k n) (hk n), pull_zero_not_mem _ _ hn n (k n) (hk n)⟩, both⟩

end CategoricalEssentialIncompleteness.V46.EquationalWordComparison
