/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ForkEndpointTheoremPoints
public import CategoricalEssentialIncompleteness.V46ForkEndpointLogicalValidity
public import CategoricalEssentialIncompleteness.V46ForkEndpointFormulaRepresentation

/-! # Strict inclusion after erasure

In Proposition 10.8 the two-element interpretation validates every endpoint theorem
and refutes the closed assertion that all elements are equal.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.RestrictionCategory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.ForkErasureWitness
open NumericalTuples (Point)
open EndpointElements ForkErasureClosure ForkFirstOrderErasure ForkDerivation.Diagram
open ForkInternalIncompleteness (A B)
local notation "S" => firstOrder
local notation "V" => ForkFirstOrderFormula.numbers

/-- The two-element interpretation on generalized elements at a component. -/
def chart (j : WalkingSpan) : EndpointSyntax.Chart (S) (W j) where
  names := (numEquiv j).symm
  test := name_test j
  bijective := EndpointCoverage.bijective j
  sum := coprod_bijective j

/-- Every formula concluded by an actual proof holds under every Boolean assignment. -/
theorem proof_sound (j : WalkingSpan)
    (p : Point ((proofFamily (axiomImage A B)).a.left.obj j)) :
    (chart j).valid (positiveAtom j) ((points j _).symm
      ((((proofFamily (axiomImage A B)).a.hom).app j).toFun p)) := by
  let Q (φ : Point (formulas.obj j)) := (chart j).valid (positiveAtom j) ((points j _).symm φ)
  apply ForkEndpointDerivations.proof_induction j Q _ _ _ _ p
  · intro z
    simpa only [Q, ← lift_comp] using
      (chart j).valid_logical (positiveAtom j) ((points j _).symm z)
  · exact ForkEndpointDerivations.axiom_leaves j ((chart j).valid (positiveAtom j)) (by
      intro v ρ
      exact ((chart j).P_atom _ _ ρ).mpr (signed_positive j v)) (by
      intro v ρ
      apply ((chart j).P_neg _ _ ρ).mpr
      exact fun hv => signed_negative j v (((chart j).P_atom _ _ ρ).mp hv))
  · intro z hz
    dsimp only [Q] at hz ⊢
    rw [← lift_comp] at hz ⊢
    exact (chart j).valid_generalization _ _ hz
  · intro z ha hi
    dsimp only [Q] at ha hi ⊢
    rw [← lift_comp] at ha hi ⊢
    exact (chart j).valid_detachment _ _ ha hi

theorem endpoint_sound (i : Bool) {x : Point (ForkEndpointSentences.carrier i)}
    (h : x ∈ ForkEndpointSentences.theorems i) :
    (chart (ForkEndpointSentences.node i)).valid (positiveAtom (ForkEndpointSentences.node i))
      ((points (ForkEndpointSentences.node i) _).symm x ≫ (S).sentenceInclusion) := by
  obtain ⟨p,hp⟩ := ForkEndpointDerivations.theorem_proof i x h
  rw [lift_comp, ← hp]
  exact proof_sound _ p

/-- The closed sentence ∀0 ∀1 (0 = 1) belongs to neither endpoint theory. -/
theorem witness_not_theorem (i : Bool) : witness i ∉ ForkEndpointSentences.theorems i := by
  intro h
  have hv := endpoint_sound i h
  rw [lifted_witness] at hv
  let j := ForkEndpointSentences.node i
  let t : EndpointSyntax.Tree (W j ⟶ labels) := .all 0 (.all 1 (.equal 0 1))
  have hh := ((chart j).P_encode (positiveAtom j) t (fun _ => false)).mp (hv _)
  have e := hh false true
  simp [EndpointSyntax.Tree.Holds, Function.update] at e

theorem endpoint_strict (i : Bool) : ForkEndpointSentences.theorems i ⊂ erasedEndpoint i :=
  endpoint_strict_of_nonmembership i (witness_not_theorem i)

theorem strict : sentenceTheory A B < (Subobject.pullback k).obj (propTheory A B) :=
  global_strict_of_endpoint false (witness_not_theorem false)

end CategoricalEssentialIncompleteness.V46.ForkErasureWitness
