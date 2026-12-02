/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46DerivationOccurrenceAlgebra
public import CategoricalEssentialIncompleteness.V46DerivationOccurrenceNumbers
public import CategoricalEssentialIncompleteness.V46DerivationOccurrenceWitnesses
public import CategoricalEssentialIncompleteness.V46DerivationOccurrencePositions

/-! # Shape, occurrence certificates and the initial inference algebra -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits
open FailureOfComposition.ConcreteEvaluator
open CategoricalEssentialIncompleteness.V46
open SyntacticPredicates SyntacticLists SyntacticDerivation SyntacticDerivation.TupleCoding
open RecursiveCodes RecursiveCodes.Traversal

example (N : ℕ) : PrimrecPred (fun d : ℕ => occurrenceVector N d ≠ 0) := shape_primrec N

example (N d : ℕ) : occurrenceVector N d = vectorOfList (visit N d) := occurrence_nat N d

variable {N : ℕ} (c : Fin (N+1) → 𝚺₁.Semisentence 1) (u v : Fin (N+1) → ℕ)

example : 𝗣𝗔 ⊢ “∀ d, !(treePredicate c u v).val d ↔ ∃ z, !(eventualGraph (rootIndex c u v)).val d z” :=
  rootIndex_domain_PA c u v

section
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

example (s w : M) : (witnessed (record c u v)).val.Evalb ![s,w] ↔
    (assigned (record c u v)).val.Evalb ![s,w] := witnessed_iff _ _ _

example (i : Fin (N+1)) (r s : M) (x : Fin i.val → M)
    (hd : occurrenceVector N (node i.val r x) ≠ 0)
    (hs : (assigned (record c u v)).val.Evalb ![s,occurrenceVector N (node i.val r x)]) :
    (c i).val.Evalb ![r] ∧
      (eventualGraph (v i)).val.Evalb ![r,ExponentialLists.entry s (ExponentialLists.length s - 1)] ∧
      (eventualGraph (u i)).val.Evalb ![r,tuple .exponential .right i.val
        (fun k => ExponentialLists.entry s (childLast N i.val x k))] := assigned_premises c u v i r s x hd hs
end

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] {F₀ : PredicateCategory T} (R : RulePresentation F₀ N)

example : T ⊢ “∀ d, !(printed T R).val d ↔ !(carrier T R).val d” := certificate_carrier_T T R

example : (carrierIso T R).hom ≫ conclusion T R = representedArrow T (rootConclusion T R) :=
  conclusion_square T R

example : certificateAlgebra T R ≅ derivationAlgebra T R := certificateAlgebraIso T R

example : IsInitial (certificateAlgebra T R) := certificateInitial T R

example (i : Fin (N+1)) :
    R.ruleMap (certificateAlgebraIso T R).inv.f i ≫ certificateConstructor T R i =
      derivationConstructor T R i ≫ (certificateAlgebraIso T R).inv.f.left :=
  certificateConstructor_transport T R i

example (B : Endofunctor.Algebra R.inference) (f : certificateAlgebra T R ⟶ B) :
    f = (certificateInitial T R).to B := (certificateInitial T R).hom_ext f _
