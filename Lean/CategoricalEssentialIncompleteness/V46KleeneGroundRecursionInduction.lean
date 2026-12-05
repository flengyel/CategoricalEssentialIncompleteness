/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneCompositionDeductions
public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveValues

/-! # PA induction on ground deductions for a primitive recursion

The leading argument of a fixed finite application is the numeral of the
recursion index. The remaining arguments may be arbitrary elements of a PA
model. Existence of a deduction with the prescribed numerical result is a
Σ₁ predicate of the index, so the base and successor deductions extend to
every index in the model.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoricalEssentialIncompleteness.V46.PrimitiveRecursiveTags
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundEquations
open KleeneEquational.Arithmetic FunctionTerms PrimitiveRecursiveEquations

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance groundRecursionISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

def appendArgument (G : 𝚺₁.Semiformula M 2) (t : M) : 𝚺₁.Semiformula M 2 :=
  let A : 𝚺₁.Semiformula M 3 := appendGraph.rew Rew.emb
  .mkSigma “l j. ∃ s, !G.val s j ∧ !A.val l s &t”

private theorem appendArgument_eval (G : 𝚺₁.Semiformula M 2) (u : M → M)
    (hg : ∀ s j : M, G.val.Eval ![s,j] id ↔ s=u j) (t l j : M) :
    (appendArgument G t).val.Eval ![l,j] id ↔ l=appendField (u j) t := by
  simp [appendArgument,hg]

def firstArgument (f : M) : 𝚺₁.Semiformula M 2 :=
  let N : 𝚺₁.Semiformula M 2 := numeralGraph.rew Rew.emb
  let A : 𝚺₁.Semiformula M 3 := appendGraph.rew Rew.emb
  let head := power 2 f
  .mkSigma “l j. ∃ n, !N.val n j ∧ !A.val l &head n”

private theorem firstArgument_eval (f l j : M) :
    (firstArgument f).val.Eval ![l,j] id ↔ l=appendField (power 2 f) (numeralValue j) := by
  simp [firstArgument]

private theorem fold_arguments (xs : List M) (G : 𝚺₁.Semiformula M 2) (u : M → M)
    (hg : ∀ s j : M, G.val.Eval ![s,j] id ↔ s=u j) (l j : M) :
    (xs.foldl appendArgument G).val.Eval ![l,j] id ↔ l=xs.foldl appendField (u j) := by
  induction xs generalizing G u with
  | nil => exact hg l j
  | cons t xs ih =>
    exact ih (appendArgument G t) (fun j => appendField (u j) t) (appendArgument_eval G u hg t)

def leadingArgumentGraph (f : M) (parameters : List M) : 𝚺₁.Semiformula M 2 :=
  (parameters.map numeralValue).foldl appendArgument (firstArgument f)

theorem leadingArgumentGraph_eval (f : M) (parameters : List M) (l j : M) :
    (leadingArgumentGraph f parameters).val.Eval ![l,j] id ↔ l=numericalApplication f (j::parameters) :=
  fold_arguments (parameters.map numeralValue) _ _ (firstArgument_eval f) l j

def HasGroundDeduction (z f : M) (c : Code) (parameters : List M) (j : M) : Prop :=
  Derivable z (numericalApplication f (j::parameters))
    (numeralValue (interpret c (pack (j::parameters))))

theorem hasGroundDeduction_definable (z f : M) (c : Code) (parameters : List M) :
    𝚺₁-Predicate (HasGroundDeduction z f c parameters) := by
  let L := leadingArgumentGraph f parameters
  let V : 𝚺₁.Semiformula M 2 := c.graph.rew Rew.emb
  let P : 𝚺₀.Semiformula M 3 := pairDef.rew Rew.emb
  let N : 𝚺₁.Semiformula M 2 := numeralGraph.rew Rew.emb
  let E : 𝚺₁.Semiformula M 3 := equationGraph.rew Rew.emb
  let A : 𝚺₁.Semiformula M 3 := componentGraph.rew Rew.emb
  let D : 𝚺₁.Semiformula M 2 := deductionTest.sigma.rew Rew.emb
  let u := pack parameters
  refine ⟨.mkSigma “j. ∃ s y n l e, !P.val s j &u ∧ !V.val y s ∧ !N.val n y ∧
    !L.val l j ∧ !E.val e l n ∧ ∃ p, !D.val p &z ∧ !A.val e 0 p”, ?_⟩
  intro v
  simp [L,V,P,N,E,A,D,u,leadingArgumentGraph_eval,pair_defined.iff,HasGroundDeduction,
    provesNumber,pack,eq_comm]

theorem ground_deduction_induction (z f : M) (c : Code) (parameters : List M)
    (base : HasGroundDeduction z f c parameters 0)
    (step : ∀ j, HasGroundDeduction z f c parameters j → HasGroundDeduction z f c parameters (j+1))
    (j : M) : HasGroundDeduction z f c parameters j := by
  induction j using ISigma1.sigma1_succ_induction
  · exact hasGroundDeduction_definable z f c parameters
  case zero => exact base
  case succ j h => exact step j h

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.GroundEquations
