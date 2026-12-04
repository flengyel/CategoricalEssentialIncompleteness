/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticSignedTheoryTruth

/-! # A common internal support excludes contradictory signed derivations -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits
open FailureOfComposition.CodedObjectMembership
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
open CategoricalEssentialIncompleteness.V46.SyntacticLists

namespace CategoricalEssentialIncompleteness.V46.ArithmeticSignedTheoryTruth
open CoveredDerivationInvariant SyntacticDerivation SyntacticSyntax
local notation "N" => (PrintedObjectCoding.Number : PredicateCategory 𝗣𝗔)
variable {V : PredicateCategory 𝗣𝗔}
variable (S : CategoricalSyntax V (fun _ => ⊥_ (PredicateCategory 𝗣𝗔)) (fun _ => N) 0)
variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local notation "P" => listObject 𝗣𝗔 N
local notation "Q" => derivationAlgebra 𝗣𝗔 (rules S)
local notation "v" => SignedFiniteFormulaValuation.valuation 𝗣𝗔 S

/-- The same concatenated support serves both derivations, including
when their internal codes and support lengths are nonstandard. -/
def jointSupport (p q : Obj 𝗣𝗔 M (Q).a.left) : Obj 𝗣𝗔 M P :=
  ⟨SyntacticSyntax.Words.append ((F 𝗣𝗔 M).map (support S) p).val
    ((F 𝗣𝗔 M).map (support S) q).val,
    (listCarrier_eval N _).mpr (by intro i hi; exact memberFormula_omega_eval _)⟩

theorem jointSupport_alpha (p q : Obj 𝗣𝗔 M (Q).a.left) :
    (FiniteSigmaOne.allEntriesCondition ArithmeticDiagonalCodes.alpha).Evalb
      ![(jointSupport S M p q).val] :=
  SignedPredicateConsistency.jointSupport_positive ArithmeticDiagonalCodes.alpha ArithmeticDiagonalCodes.beta S M p q

theorem joint_left_truth (p q : Obj 𝗣𝗔 M (Q).a.left) :
    TrueAt 𝗣𝗔 M v (jointSupport S M p q) ((F 𝗣𝗔 M).map (Q).a.hom p) :=
  SignedPredicateConsistency.joint_left_truth ArithmeticDiagonalCodes.alpha ArithmeticDiagonalCodes.beta S M ArithmeticDiagonalCodes.output_disjoint p q

theorem joint_right_truth (p q : Obj 𝗣𝗔 M (Q).a.left) :
    TrueAt 𝗣𝗔 M v (jointSupport S M p q) ((F 𝗣𝗔 M).map (Q).a.hom q) :=
  SignedPredicateConsistency.joint_right_truth ArithmeticDiagonalCodes.alpha ArithmeticDiagonalCodes.beta S M ArithmeticDiagonalCodes.output_disjoint p q

/-- A formula and its negation cannot both be true at the same support. -/
theorem trueAt_not_negation (l : Obj 𝗣𝗔 M P) (f : Obj 𝗣𝗔 M S.algebra.a.2)
    (hf : TrueAt 𝗣𝗔 M v l f)
    (hn : TrueAt 𝗣𝗔 M v l ((F 𝗣𝗔 M).map S.negationConstructor f)) : False :=
  SignedPredicateConsistency.trueAt_not_negation S M l f hf hn

/-- In every model of Peano arithmetic, no two internal derivations conclude
a formula and its negation. -/
theorem no_contradictory_derivations (p q : Obj 𝗣𝗔 M (Q).a.left)
    (h : (F 𝗣𝗔 M).map (Q).a.hom q =
      (F 𝗣𝗔 M).map S.negationConstructor ((F 𝗣𝗔 M).map (Q).a.hom p)) : False :=
  SignedPredicateConsistency.no_contradictory_derivations ArithmeticDiagonalCodes.alpha ArithmeticDiagonalCodes.beta S M ArithmeticDiagonalCodes.output_disjoint p q h

end CategoricalEssentialIncompleteness.V46.ArithmeticSignedTheoryTruth
