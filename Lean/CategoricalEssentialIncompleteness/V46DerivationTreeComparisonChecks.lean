/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46DerivationTreeMatching

/-! # Ordered constructors, conclusions and folds for the paired trees of Lemma 6.8 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
open CategoricalEssentialIncompleteness.V46.SyntacticLists
open CategoricalEssentialIncompleteness.V46.SyntacticDerivation
open CategoricalEssentialIncompleteness.V46.SyntacticDerivation.TupleCoding

example (k l : Pairing) (o p : Association) (n : ℕ) :
    𝗣𝗔 ⊢ inverseSentence (conversion k o l p n) (conversion l p k o n) :=
  conversion_inverse_PA k l o p n

example (x : ℕ) : (conversion .square .left .exponential .right 0).value x = x ∧
    (conversion .square .left .exponential .right 1).value x = x := ⟨rfl,rfl⟩

example (x y : ℕ) : tuple .exponential .left 2 ![x,y] = tuple .exponential .right 2 ![x,y] := rfl

example : tuple .exponential .left 3 ![0,0,1] = (2 : ℕ) ∧
    tuple .square .left 3 ![0,0,1] = (1 : ℕ) ∧ tuple .exponential .right 3 ![0,0,1] = (4 : ℕ) := by
  change ExponentialPairing.code (ExponentialPairing.code 0 0) 1 = 2 ∧
    Arithmetic.pair (Arithmetic.pair 0 0) 1 = 1 ∧
    ExponentialPairing.code 0 (ExponentialPairing.code 0 1) = (4 : ℕ)
  simp only [ExponentialPairing.code_nat]
  norm_num [Arithmetic.pair]

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]
variable {F₀ : PredicateCategory T} {N : ℕ} (R : RulePresentation F₀ N)
variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open RecursiveCodes StandardInduction

example : derivationAlgebra T R ≅ treeAlgebra T R := algebraIso T R

example : IsInitial (treeAlgebra T R) := treeInitial T R

example : (wordIso T R).hom ≫ conclusion T R = (derivationAlgebra T R).a.hom :=
  wordIso_conclusion T R

example (i : Fin (N+1)) : R.ruleMap (overIso T R).hom i ≫ treeConstructor T R i =
    derivationConstructor T R i ≫ (wordIso T R).hom := wordIso_constructor T R i

example (i : Fin (N+1)) (r : Obj T M (R.ruleObject (derivationAlgebra T R).a i)) :
    ((F T M).map (treeConstructor T R i) ((F T M).map (R.ruleMap (overIso T R).hom i) r)).val =
      node i.val ((F T M).map (inputLabel T R i) r).val
        (fun k => ((F T M).map (encode T R) ((F T M).map (StandardInduction.typedChild T R i k) r)).val) :=
  treeConstructor_node T R M i r

example (i : Fin (N+1)) (a : M) (d : Fin i.val → M) :
    (carrier T R).val.Evalb ![node i.val a d] ↔
      ∃ r : Obj T M (R.instances i), r.val = a ∧
      ∃ p : Fin i.val → Obj T M (carrier T R), (∀ k, (p k).val = d k) ∧
        ∀ k, (F T M).map (R.premises i ≫ finiteChild T F₀ i.val k) r =
          (F T M).map (conclusion T R) (p k) := node_domain T R M i a d

example (A : Endofunctor.Algebra R.inference) :
    (treeAlgebra T R).str ≫ ((treeInitial T R).to A).f =
      R.inference.map ((treeInitial T R).to A).f ≫ A.str := fold_constructor T R A
