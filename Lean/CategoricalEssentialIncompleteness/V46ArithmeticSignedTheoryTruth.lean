/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SignedPredicateConsistency

/-! # The internal truth invariant for the arithmetic diagonal axioms -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
open CategoricalEssentialIncompleteness.V46.SyntacticLists

namespace CategoricalEssentialIncompleteness.V46.ArithmeticSignedTheoryTruth
open CoveredDerivationInvariant SyntacticDerivation SyntacticSyntax ArithmeticSignedAtoms
local notation "N" => (PrintedObjectCoding.Number : PredicateCategory 𝗣𝗔)
variable {V : PredicateCategory 𝗣𝗔}
variable (S : CategoricalSyntax V (fun _ => ⊥_ (PredicateCategory 𝗣𝗔)) (fun _ => N) 0)

def axioms : Limits.coprod (C := PredicateCategory 𝗣𝗔)
    ArithmeticDiagonalCodes.alpha ArithmeticDiagonalCodes.beta ⟶ S.sentenceObject :=
  coprod.desc (numberInclusion ArithmeticDiagonalCodes.alpha ≫ NullaryInterpretation.atomSentence S)
    (numberInclusion ArithmeticDiagonalCodes.beta ≫ NullaryInterpretation.atomSentence S ≫ S.sentenceNegation)

def rules : RulePresentation S.algebra.a.2 2 :=
  firstOrderRules S.logicalAxioms S.sentenceInclusion (axioms S)
    S.quantifierConstructor S.implicationConstructor

def support : (derivationAlgebra 𝗣𝗔 (rules S)).a.left ⟶
    listObject 𝗣𝗔 ArithmeticDiagonalCodes.alpha :=
  SignedDerivation.positiveSupport 𝗣𝗔 S.logicalAxioms S.sentenceInclusion (axioms S)
    S.quantifierConstructor S.implicationConstructor

variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local notation "P" => listObject 𝗣𝗔 N
local notation "v" => SignedFiniteFormulaValuation.valuation 𝗣𝗔 S
local notation "leaf" => SignedDerivation.positiveLeafAssignment 𝗣𝗔 S.logicalParameters
  ArithmeticDiagonalCodes.alpha ArithmeticDiagonalCodes.beta

/-- The singleton fold has the canonical one-entry vector code. -/
theorem singleton_value (C : PredicateCategory 𝗣𝗔) (a : Obj 𝗣𝗔 M C) :
    ((F 𝗣𝗔 M).map (stableListAlgebra 𝗣𝗔 C).singleton a).val = adjoin a.val 0 :=
  SignedPredicateConsistency.singleton_value M C a

/-- All nullary labels are true on a covering alpha-support. -/
theorem leaf_truth (l : Obj 𝗣𝗔 M P)
    (hl : (FiniteSigmaOne.allEntriesCondition ArithmeticDiagonalCodes.alpha).Evalb ![l.val])
    (a : Obj 𝗣𝗔 M ((rules S).instances 0))
    (hc : ArithmeticFiniteCoverage.Covers ((F 𝗣𝗔 M).map leaf a).val l.val) :
    TrueAt 𝗣𝗔 M v l ((F 𝗣𝗔 M).map ((rules S).conclusion 0) a) :=
  SignedPredicateConsistency.leaf_truth ArithmeticDiagonalCodes.alpha ArithmeticDiagonalCodes.beta S M ArithmeticDiagonalCodes.output_disjoint l hl a hc

/-- Every internal derivation of the diagonal signed calculus is true on
any alpha-support covering its positive leaves. -/
theorem internal_truth (l : Obj 𝗣𝗔 M P)
    (hl : (FiniteSigmaOne.allEntriesCondition ArithmeticDiagonalCodes.alpha).Evalb ![l.val])
    (q : Obj 𝗣𝗔 M (derivationAlgebra 𝗣𝗔 (rules S)).a.left)
    (hc : ArithmeticFiniteCoverage.Covers ((F 𝗣𝗔 M).map (support S) q).val l.val) :
    TrueAt 𝗣𝗔 M v l ((F 𝗣𝗔 M).map (derivationAlgebra 𝗣𝗔 (rules S)).a.hom q) :=
  SignedPredicateConsistency.internal_truth ArithmeticDiagonalCodes.alpha ArithmeticDiagonalCodes.beta S M ArithmeticDiagonalCodes.output_disjoint l hl q hc

end CategoricalEssentialIncompleteness.V46.ArithmeticSignedTheoryTruth
