/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticWordSelector
public import CategoricalEssentialIncompleteness.V46ArithmeticWordTheoremCodes
public import CategoricalEssentialIncompleteness.V46ArithmeticWordAxiomPresentations
public import CategoricalEssentialIncompleteness.V46ArithmeticWordConclusion
public import CategoricalEssentialIncompleteness.V46ArithmeticWordSearch
public import CategoricalEssentialIncompleteness.V46ArithmeticWordSlice
public import CategoricalEssentialIncompleteness.V46PourElPresentation
public import CategoricalEssentialIncompleteness.V46PourElRuleEnumeration
public import CategoricalEssentialIncompleteness.V46EquationalSignedExtensions
public import CategoricalEssentialIncompleteness.V46EquationalStandardSeparability
public import CategoricalEssentialIncompleteness.V46EquationalTheoryObservations
public import CategoricalEssentialIncompleteness.V46EquationalSentenceNormalization
public import CategoricalEssentialIncompleteness.V46NumericalDomainCoding
public import CategoricalEssentialIncompleteness.V46KleeneCompositionDeductions
public import CategoricalEssentialIncompleteness.V46DerivationTreeComparison

/-! # Arithmetic word codes, selected occurrences, and fixed theory indices -/

public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46
open ArithmeticWordCodes ArithmeticWordSentences ArithmeticWordSelector
open KleeneEquational KleeneEquational.PrimeCoordinates KleeneComputation.DiagonalProofBounds
open NamedArithmeticSignature

section
open CategoryTheory CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness SyntacticPredicates
local notation "G" => OriginalTrace.graph
local notation "Ω" => ProgramClasses.number 𝗣𝗔

example (Γ : Carrier) (ψ : NamedArithmeticSignature.Formula) :
    (EquationalArithmeticComparison.formulaAxioms Γ).val.Evalb ![formulaCode ψ] ↔ Γ.val.Evalb ![word ψ] :=
  EquationalArithmeticComparison.formulaAxioms_at Γ ψ

example (Γ : Carrier) : 𝗣𝗔 ⊢ inclusionSentence (EquationalSentenceDomains.provability Γ)
    ArithmeticWordSentences.predicate :=
  EquationalSentenceDomains.provability_implies_sentence_PA Γ

example (d : ℕ) : EquationalArithmeticComparison.numeralSubstitution d =
    EquationalArithmeticComparison.writtenMap (NamedArithmeticLiteralTotal.theta
      (namedAlpha G d) (free_variables G d)) :=
  EquationalArithmeticComparison.numeralSubstitution_composite d

example (Γ : Carrier) :
    (EquationalSentenceNormalization.conclusion Γ).hom.hom =
      OriginalTrace.homEquiv 𝗣𝗔 Ω Ω (Quotient.mk _ (EquationalSentenceDomains.conclusionIndex Γ)) :=
  EquationalSentenceNormalization.conclusion_program Γ

example (d : ℕ) (Γ : Carrier) : 𝗣𝗔 ⊢ EquationalFixedProofSearch.searchLaws d Γ :=
  EquationalFixedProofSearch.search_PA d Γ

example (d : ℕ) (Γ : Carrier) :
    (PrintedObjectCoding.comparison 𝗣𝗔).map (EquationalFixedProofSearch.lift d Γ) =
      OriginalTrace.homEquiv 𝗣𝗔 .omega (.coproduct .omega .omega) (Quotient.mk _ (EquationalFixedProofSearch.index d Γ)) :=
  EquationalFixedProofSearch.lift_normalized d Γ

example (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence G d) (Γ : Carrier)
    (hPA : ArithmeticNamedAxiomComparison.ExtendsPA (EquationalArithmeticComparison.formulaAxioms Γ))
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system (EquationalArithmeticComparison.formulaAxioms Γ))) :
    EquationalSentenceNormalization.theory Γ ⊔ Idem.pull EquationalSentenceNormalization.negation
      (EquationalSentenceNormalization.theory Γ) ≠ ⊤ :=
  EquationalSentenceNormalization.source_noncoverage d hd Γ hPA hc

example (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (d : ℕ) (x : M) :
    ((PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 M).map
      (EquationalSentenceDomains.substitution d) (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 M x)).val.val =
      ArithmeticWordSearch.thetaValue G d x :=
  EquationalSentenceDomains.substitution_value M d x

example (Γ : Carrier) (hPA : ArithmeticNamedAxiomComparison.ExtendsPA (EquationalArithmeticComparison.formulaAxioms Γ))
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system (EquationalArithmeticComparison.formulaAxioms Γ)))
    {I : Type} (U : Ultrafilter I) : EquationalWordComparison.DisjointEvidence Γ (ArithmeticUltrapower.Model U) :=
  EquationalWordComparison.ultrapower_disjoint Γ hPA hc U

example (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence G d) (Γ : Carrier)
    (hPA : ArithmeticNamedAxiomComparison.ExtendsPA (EquationalArithmeticComparison.formulaAxioms Γ))
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system (EquationalArithmeticComparison.formulaAxioms Γ))) :
    let A := EquationalArithmeticComparison.formulaAxioms Γ
    ∃ g : Ω ⟶ Ω, isTotal g ∧ ∃ k : ℕ → ℕ,
      (∀ n : ℕ, k n ∈ ((SyntacticModel.modelFunctor 𝗣𝗔 ℕ).map g.hom n : Part ℕ)) ∧
      ∀ n : ℕ,
        let ψ := instanceFormula G d (k n)
        (namedAlpha G d).substitute 0 (numeral (k n)) = some ψ ∧ ψ.freeVariables = [] ∧
          ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound A ψ ∧
          ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound A (.neg ψ) :=
  EquationalArithmeticComparison.total_undecidable_family d hd _ hPA hc

example (A : Carrier) (hA : ArithmeticNamedAxiomComparison.ExtendsPA A)
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system A)) :
    Numerical.RecursivelyInseparable (theoremCodes A) (EquationalWordInseparability.refutationCodes A) := by
  obtain ⟨d, _, hd, _⟩ := ArithmeticWordSelector.original_assignment
  exact EquationalWordInseparability.recursively_inseparable d hd A hA hc

example (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence G d) (A : Carrier) (hA : NumericalArithmetic.ContainsPA A) :
    let t := EquationalNumericalSentences.theoremIdem
    let θ := EquationalNumericalSentences.theta d
    let ν := EquationalNumericalSentences.nu
    let tPA := t NumericalArithmetic.Incompleteness.paAxioms
    EquationalNumericalDiagonal.includedEven ≤ Idem.pull θ tPA ∧
      EquationalNumericalDiagonal.includedOdd ≤ Idem.pull θ (Idem.pull ν tPA) ∧ tPA ≤ t A :=
  EquationalNumericalSentences.domain_inclusions d hd A hA

example (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence G d) :
    Numerical.RecursivelyInseparable (EquationalWordInseparability.evenSet d)
      (EquationalWordInseparability.oddSet d) :=
  EquationalNumericalDiagonal.recursively_inseparable d hd

example {W : ClassicalPrograms.Rec} (c c' : Idem W) (hc : Complementary c c') :
    ∃ s : W ⟶ CoprodStruct.coprod W W, isTotal s ∧
      c.hom ≫ s = c.hom ≫ CoprodStruct.i1 W W ∧ c'.hom ≫ s = c'.hom ≫ CoprodStruct.i0 W W :=
  NumericalConditionals.source_conditional c c' hc

example (W : ClassicalPrograms.Rec) : Idem W ≃o {D : Set ℕ // REPred (· ∈ D)} :=
  NumericalConditionals.codedDomainOrderIso W

example (d : ℕ) {T U : NamedTheoryObservations.Theory} (f : T ⟶ U) :
    ((EquationalTheoryObservations.observationFunctor d).map f).map = 𝟙 ClassicalPrograms.U :=
  EquationalTheoryObservations.inclusion_value d f

end

example (hPA : Entailment.Consistent 𝗣𝗔) :
    Entailment.Consistent (insert StandardSeparability.proofExists.val 𝗣𝗔) :=
  EquationalStandardSeparability.extension_consistent hPA

example (d : ℕ) :
    let U := EquationalStandardSeparability.proofExtension
    let Q := LocalConnectedness.SyntacticExtension.rangeFunctor 𝗣𝗔 U
    let guarded := StandardSeparability.conjunction StandardSeparability.guard
    Q.mapIdem (SyntacticPredicates.predicateIdem 𝗣𝗔 (guarded (alpha OriginalTrace.graph d))) =
      SyntacticPredicates.predicateIdem U (alpha OriginalTrace.graph d) ∧
    Q.mapIdem (SyntacticPredicates.predicateIdem 𝗣𝗔 (guarded (beta OriginalTrace.graph d))) =
      SyntacticPredicates.predicateIdem U (beta OriginalTrace.graph d) :=
  ⟨EquationalStandardSeparability.quotient_conjunction _, EquationalStandardSeparability.quotient_conjunction _⟩

example (s k : ℕ) (hk : IsLeast {i : ℕ | s < 2 ^ i} k) : negate s = s + 16 * 2 ^ k := by
  rw [negate_at_least_power s k hk,negationSuffix_eq]

example : negate 0 = 16 ∧ negate 1 = 33 ∧ negate 2 = 66 := by
  rw [negate_eq,negate_eq,negate_eq,negationSuffix_eq]
  decide

example : ExponentialLists.cons (1 : ℕ) 0 = 2 ∧ adjoin (1 : ℕ) 0 = 3 := by
  constructor
  · norm_num [ExponentialLists.cons_nat]
  · norm_num [adjoin, Arithmetic.pair]

example (u v : ℕ) :
    ExponentialLists.cons ((SyntaxLabelRecords.Constructor.variableName (d := bound)).record 0) u ≠
      adjoin ((SyntaxLabelRecords.Constructor.variableName (d := bound)).polynomialRecord 0) v := by
  have printed : ExponentialLists.cons ((SyntaxLabelRecords.Constructor.variableName (d := bound)).record 0) u =
      8 * (2 * u + 1) := by
    norm_num [SyntaxLabelRecords.Constructor.record, SyntaxLabelRecords.Constructor.tag,
      SyntaxLabelRecords.Constructor.labelled, ExponentialLists.cons_nat]
  have native : adjoin ((SyntaxLabelRecords.Constructor.variableName (d := bound)).polynomialRecord 0) v =
      v * v + 1 := by
    by_cases h : 0 < v
    · simp [SyntaxLabelRecords.Constructor.polynomialRecord, adjoin, Arithmetic.pair, h]
    · have h0 : v = 0 := by omega
      subst v
      norm_num [SyntaxLabelRecords.Constructor.polynomialRecord,adjoin,Arithmetic.pair]
  rw [printed,native]
  intro h
  have hmod : (v*v+1)%4 = 0 := by omega
  rw [Nat.add_mod,Nat.mul_mod] at hmod
  have bound4 := Nat.mod_lt v (by decide : 0 < 4)
  have residues : v%4=0 ∨ v%4=1 ∨ v%4=2 ∨ v%4=3 := by omega
  rcases residues with h0 | h1 | h2 | h3 <;> norm_num [*] at hmod

example (φ : NamedArithmeticSignature.Formula) :
    negate (word φ) = word (.neg φ) := negate_formula φ

example (A W : Set PourElPresentation.Sentence) (b : PourElPresentation.Sentence) (hb : b ∈ A)
    (φ : NamedArithmeticSignature.Formula) :
    PourElPresentation.Derives (A ∪ W) [b.val] φ ↔ PourElPresentation.Derives (A ∪ W) [] φ :=
  PourElPresentation.derives_iff A W b hb φ

example (e : ℕ) (φ : NamedArithmeticSignature.Formula) :
    (gamma OriginalTrace.graph e).val.Evalb ![formulaCode φ] ↔ φ.freeVariables=[] ∧
      (ArithmeticNamedAxiomComparison.PAAxiom φ ∨
        ∃ y : ℕ, OriginalTrace.graph.val.Evalb ![e,word φ,y]) :=
  axiom_at OriginalTrace.graph OriginalTrace.agreement_PA e φ

example (d a e : ℕ) :
    code (PrintedSentenceMorphism.interpretation.map (selector OriginalTrace.graph d a)
      (PrintedSentenceMorphism.point e)) = word (instanceFormula OriginalTrace.graph d (EquationalParameters.specialize a e)) :=
  selector_value OriginalTrace.graph d a e

example (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2)
    (h : 𝗣𝗔 ⊢ OriginalTrace.leastPresentationLaws C R) :
    ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence (OriginalTrace.presentation C R) d) ∧
      Assignment (OriginalTrace.presentation C R) d a := assignment_of_least C R h

example : ∃ C : 𝚺₀.Semisentence 3, NumberingRepresentationObstruction.binumerates C BoundedRules.firstTest ∧
    𝗣𝗔 ⊬ OriginalTrace.leastPresentationLaws C BoundedValidity.output :=
  OriginalTrace.binumeration_without_least_laws

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e : ℕ)
    (x : SyntacticLists.Obj 𝗣𝗔 M ArithmeticIndexedAxioms.sentencePredicate) :
    (ArithmeticWordConclusion.provability OriginalTrace.graph).val.Evalb
        ![(e : M),SyntaxLabelRecords.fromPolynomialWord bound x.val] ↔
      (KleeneComputation.SignedSearch.theoremCarrier (gamma OriginalTrace.graph e)).val.Evalb ![x.val] :=
  ArithmeticWordProvabilityComparison.sentence_fiber _ OriginalTrace.agreement_PA e x

example (e : ℕ) (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence OriginalTrace.graph d)
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system (gamma OriginalTrace.graph e))) :
    let a := ArithmeticWordSearch.index OriginalTrace.graph d
    let s := thetaWord OriginalTrace.graph d (EquationalParameters.specialize a e)
    s ∉ ArithmeticWordCodes.theoremCodes (gamma OriginalTrace.graph e) ∧
      negate s ∉ ArithmeticWordCodes.theoremCodes (gamma OriginalTrace.graph e) :=
  (ArithmeticWordSearch.assignment _ d OriginalTrace.agreement_PA hd).2.2 e hc

section
open GroundEquations KleeneEquational.Arithmetic FunctionTerms
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example {z l f call v : M} (hf : letter 29 f) (hl : ClosedTerm l) (hc : ClosedTerm call)
    (hn : numericalApp call) (source : Derivable z l (app f [call, call]))
    (step : Derivable z call (numeralValue v)) :
    Derivable z l (app f [numeralValue v,call]) := by
  apply reduce_argument (before := []) (after := [call]) hf hl hc hn (by simp) _ source step
  simpa using hc

example (c d e : M) : binaryStep c d e ↔ numericalEq e ∧ closedEq d ∧
    c = equationNumber (coordinate 1 d) (coordinate 2 c) ∧
    ∃ u < coordinate 2 d, term u ∧ occurs u 25 ∧
      substitutionValue 25 (coordinate 1 e) u = coordinate 2 d ∧
      substitutionValue 25 (coordinate 2 e) u = coordinate 2 c :=
  binaryStep_iff_marked_right c d e

end

section
open CategoryTheory CategoryTheory.Limits SyntacticPredicates SyntacticDerivation
open SyntacticDerivation.TupleCoding

example (source target : TupleCoding.Pairing) (n : ℕ) :
    let forward := conversion source .left target .right n
    let backward := conversion target .right source .left n
    (𝗣𝗔 ⊢ inverseSentence forward backward) ∧ (𝗣𝗔 ⊢ inverseSentence backward forward) :=
  ⟨conversion_inverse_PA source target .left .right n, conversion_inverse_PA target source .right .left n⟩

local notation "Num" => (PrintedObjectCoding.Number : PredicateCategory 𝗣𝗔)
example (d : ℕ) :
    let F := SyntacticDerivation.nullaryPresentations 𝗣𝗔 Num
    let a := Subobject.mk (C := PredicateCategory 𝗣𝗔) (ArithmeticSignedAtoms.numberInclusion (alpha OriginalTrace.graph d))
    let b := Subobject.mk (C := PredicateCategory 𝗣𝗔) (ArithmeticSignedAtoms.numberInclusion (beta OriginalTrace.graph d))
    (F.presentation Num).Consistent (SignedFirstOrder.theory F a b).val :=
  EquationalSignedTheory.predicate_signed_consistent OriginalTrace.graph OriginalTrace.agreement_PA d
    (SyntacticDerivation.nullaryPresentations 𝗣𝗔 Num)

variable {V : PredicateCategory 𝗣𝗔}
variable (S : CategoricalSyntax V (fun _ => ⊥_ (PredicateCategory 𝗣𝗔)) (fun _ => Num) 0)
variable (G : 𝚺₁.Semisentence 3) (d : ℕ)
local notation "R" => SignedPredicateConsistency.rules (alpha G d) (beta G d) S

example : (derivationAlgebra 𝗣𝗔 (R)).a ≅ Over.mk (RecursiveCodes.conclusion 𝗣𝗔 (R)) :=
  RecursiveCodes.overIso 𝗣𝗔 (R)

example : derivationAlgebra 𝗣𝗔 (R) ≅ RecursiveCodes.treeAlgebra 𝗣𝗔 (R) :=
  RecursiveCodes.algebraIso 𝗣𝗔 (R)

end

#print axioms EquationalSignedTheory.model_even
#print axioms EquationalArithmeticComparison.formulaAxioms_at
#print axioms EquationalArithmeticComparison.enumerable_axioms
#print axioms EquationalArithmeticComparison.numeralSubstitution_composite
#print axioms EquationalArithmeticComparison.numeralSubstitution_value
#print axioms EquationalArithmeticComparison.program_index
#print axioms EquationalArithmeticComparison.diagonal_bounds
#print axioms EquationalArithmeticComparison.interpreted_domains
#print axioms EquationalArithmeticComparison.source_noncoverage
#print axioms EquationalArithmeticComparison.total_undecidable_family
#print axioms EquationalArithmeticComparison.ultrapower_noncoverage
#print axioms EquationalSentenceDomains.sentence_pullback
#print axioms EquationalSentenceDomains.index_represents
#print axioms EquationalSentenceDomains.provability_graph
#print axioms EquationalSentenceDomains.provability_written
#print axioms EquationalSentenceDomains.negation_value
#print axioms EquationalSentenceDomains.substitution_normalized
#print axioms EquationalSentenceDomains.substitution_value
#print axioms EquationalSentenceDomains.interpreted_theory
#print axioms EquationalSentenceDomains.range_class
#print axioms EquationalFixedProofSearch.graph_exact
#print axioms EquationalFixedProofSearch.search_PA
#print axioms EquationalFixedProofSearch.lift_normalized
#print axioms EquationalFixedProofSearch.mem_lift
#print axioms EquationalFixedProofSearch.conditional
#print axioms EquationalWordComparison.same_inputs
#print axioms EquationalWordComparison.diagonal_bounds
#print axioms EquationalWordComparison.comparison
#print axioms EquationalWordComparison.source_noncoverage
#print axioms EquationalWordComparison.standard_family
#print axioms EquationalWordComparison.interpreted_domains
#print axioms EquationalWordComparison.standard_disjoint
#print axioms EquationalWordComparison.ultrapower_disjoint
#print axioms EquationalSentenceNormalization.transport_range
#print axioms EquationalSentenceNormalization.conclusion_program
#print axioms EquationalSentenceNormalization.range_class
#print axioms EquationalSentenceNormalization.identity_class
#print axioms EquationalSentenceNormalization.source_noncoverage
#print axioms NumericalConditionals.codedDomainOrderIso
#print axioms NumericalConditionals.complemented_iff_recursive
#print axioms NumericalConditionals.pairOfSets
#print axioms NumericalConditionals.pair_morphism_iff
#print axioms EquationalWordInseparability.conditional_index
#print axioms EquationalWordInseparability.diagonal_no_separator
#print axioms EquationalWordInseparability.signed_words
#print axioms EquationalWordInseparability.recursively_inseparable
#print axioms EquationalWordInseparability.decidable_of_cover
#print axioms EquationalWordInseparability.extension_incomplete
#print axioms EquationalNumericalDiagonal.evaluator_isTuring
#print axioms NumericalConditionals.codedDomain_decidable
#print axioms NumericalConditionals.source_conditional
#print axioms EquationalNumericalDiagonal.included_inseparable
#print axioms EquationalNumericalDiagonal.recursively_inseparable
#print axioms EquationalNumericalSentences.sentenceIso
#print axioms EquationalNumericalSentences.negation_square
#print axioms EquationalNumericalSentences.substitution_square
#print axioms EquationalNumericalSentences.theorem_support
#print axioms EquationalNumericalSentences.domain_inclusions
#print axioms EquationalNumericalSentences.categorical_incompleteness
#print axioms EquationalTheoryObservations.signed_derivations
#print axioms EquationalTheoryObservations.pullback_supports
#print axioms EquationalTheoryObservations.observationFunctor
#print axioms EquationalTheoryObservations.diagonalToObservation
#print axioms EquationalTheoryObservations.recursively_inseparable
#print axioms EquationalStandardSeparability.extension_consistent
#print axioms EquationalStandardSeparability.quotient_conjunction
#print axioms EquationalStandardSeparability.quotient_predicate
#print axioms EquationalStandardSeparability.quotient_diagonal
#print axioms EquationalStandardSeparability.guarded_diagonal
#print axioms EquationalStandardSeparability.standard_separability_counterexample
#print axioms EquationalSignedTheory.model_odd
#print axioms EquationalSignedTheory.splitSubobject_mk
#print axioms EquationalSignedTheory.axiomSummands
#print axioms EquationalSignedTheory.signed_derivation_image
#print axioms EquationalSignedTheory.predicate_signed_consistent
#print axioms EquationalSignedTheory.splitting_objects
#print axioms EquationalSignedTheory.splitting_inclusions
#print axioms EquationalSignedTheory.signed_theory
#print axioms EquationalSignedTheory.signedPoint_over
#print axioms EquationalSignedTheory.extensionPoint_over
#print axioms EquationalSignedTheory.extension_essentially_incomplete
#print axioms EquationalSignedTheory.decision_values
#print axioms EquationalSignedTheory.no_total_extension
#print axioms EquationalSignedTheory.postcomposition
#print axioms EquationalSignedTheory.split_turing_categories
#print axioms EquationalSignedTheory.full_subcategory
#print axioms EquationalSignedTheory.recursionCategory
#print axioms EquationalSignedTheory.splitting_preserves_restriction
#print axioms EquationalSignedTheory.original_faithful
#print axioms EquationalSignedTheory.original_value
#print axioms EquationalSignedTheory.original_evaluator_isTuring
#print axioms EquationalSignedTheory.consistency_PA
#print axioms GroundEquations.context_lt_right
#print axioms OriginalTrace.binumeration_without_least_laws
#print axioms ExponentialLists.append_eq_add_mul_pow
#print axioms ArithmeticWordCodes.negate_primrec
#print axioms ArithmeticWordCodes.negate_strictMono
#print axioms ArithmeticWordCodes.lt_negate
#print axioms ArithmeticWordCodes.formulaCodes_computable
#print axioms ArithmeticWordCodes.sentenceCodes_computable
#print axioms ArithmeticWordCodes.infinitely_many_sentences
#print axioms ArithmeticWordCodes.infinitely_many_open_formulas
#print axioms ArithmeticWordCodes.infinitely_many_nonsentences
#print axioms ArithmeticWordCodes.theoremCodes_enumerable
#print axioms ArithmeticWordCodes.doubleNegation
#print axioms ArithmeticWordCodes.negate_mem_formulaCodes
#print axioms ArithmeticWordCodes.negate_mem_sentenceCodes
#print axioms ArithmeticWordCodes.double_negation_iff
#print axioms ArithmeticWordSearch.consistent_fiber
#print axioms ArithmeticWordSearch.interpreted_fiber
#print axioms ArithmeticWordSentences.selector_composite
#print axioms ArithmeticWordConclusion.represents_conclusion
#print axioms ArithmeticWordConclusion.domain_PA
#print axioms ArithmeticWordConclusion.support_PA
#print axioms ArithmeticWordConclusion.productSentence_PA
#print axioms ArithmeticWordConclusion.individual_range_PA
#print axioms ArithmeticWordConclusion.numeral_factorizations
#print axioms PourElPresentation.RuleEnumeration.logicalAxioms_standard
#print axioms PourElPresentation.RuleEnumeration.rules_at
#print axioms PourElPresentation.RuleEnumeration.derives_iff_mem_closed
#print axioms PourElPresentation.RuleEnumeration.uniformly_enumerable
#print axioms PourElPresentation.RuleEnumeration.axioms_enumerable
#print axioms PourElPresentation.hilbert_iff
#print axioms PourElPresentation.deduction
#print axioms PourElPresentation.essential_consistency
#print axioms ArithmeticWordSentences.sentenceIso
#print axioms ArithmeticWordSelector.axiom_fiber
#print axioms ArithmeticWordAxiomFibers.numeral_square
#print axioms ArithmeticWordAxiomPresentations.enumerable_iff_domain
#print axioms ArithmeticWordAxiomPresentations.enumerable_sentence_axioms
#print axioms ArithmeticWordAxiomPresentations.fiber_reading
#print axioms ArithmeticWordAxiomPresentations.equal_standard_axioms_unprovable
#print axioms ArithmeticWordDerivationFamily.fiberInitial
#print axioms ArithmeticWordSlice.stableInitial
#print axioms ArithmeticWordDerivationFamily.tree_square
#print axioms ArithmeticWordDerivationFamily.sentence_square
#print axioms ArithmeticWordDerivationFamily.sentenceTheory_fiber
#print axioms ArithmeticWordConclusion.realization_conclusion
#print axioms ArithmeticWordConclusion.domain
#print axioms ArithmeticWordConclusion.projections
#print axioms ArithmeticWordConclusion.rangeSentence_PA
#print axioms ArithmeticWordConclusion.numeral_PA
#print axioms ArithmeticWordDerivationTranslation.axiom_square
#print axioms ArithmeticWordDerivationTranslation.forward_conclusion
#print axioms ArithmeticWordDerivationTranslation.backward_conclusion
#print axioms ArithmeticWordProvabilityComparison.formulaFiber_PA
#print axioms ArithmeticWordSearch.positive_at
#print axioms ArithmeticWordSearch.negative_at
#print axioms ArithmeticWordSearch.domain
#print axioms ArithmeticWordSearch.sound
#print axioms ArithmeticWordSearch.diagonal_application
#print axioms ArithmeticWordSearch.effective_extensibility
#print axioms ArithmeticWordSearch.original_assignment
#print axioms ArithmeticWordSearch.uniform_independent_sentences
#print axioms ArithmeticWordSearch.assignment_of_least
#print axioms ArithmeticWordSelector.wordProvability_numeral
#print axioms ArithmeticWordSelector.EffectiveExtension.selector_primrec
#print axioms ArithmeticWordSelector.EffectiveExtension.effective_extension
#print axioms ArithmeticWordSelector.original_assignment
#print axioms ArithmeticWordSelector.assignment_of_least

end CategoricalEssentialIncompleteness.V46
