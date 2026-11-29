/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ForkEndpointAtoms
public import CategoricalEssentialIncompleteness.V46ForkEndpointDerivations
public import CategoricalEssentialIncompleteness.V46ForkEndpointImages

/-! # Derivations of endpoint theorems

For the theory of Proposition 10.8, each point of the endpoint theorem subobject
is the conclusion of a proof in the signed presentation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.RestrictionCategory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.ForkEndpointDerivations
open NumericalTuples (Point)
open EndpointElements ForkErasureClosure ForkFirstOrderErasure ForkDerivation.Diagram
open ForkInternalIncompleteness (A B)
local notation "S" => firstOrder
local notation "V" => ForkFirstOrderFormula.numbers

/-- Membership in the generated sentence image yields a point of the proof algebra
whose conclusion is the original sentence's formula. -/
theorem theorem_proof (i : Bool) (x : Point (ForkEndpointSentences.carrier i))
    (hx : x ∈ ForkEndpointSentences.theorems i) :
    ∃ p : Point ((proofFamily (axiomImage A B)).a.left.obj (ForkEndpointSentences.node i)),
      (((proofFamily (axiomImage A B)).a.hom).app (ForkEndpointSentences.node i)).toFun p =
      ((S).sentenceInclusion.app (ForkEndpointSentences.node i)).toFun x := by
  let j := ForkEndpointSentences.node i
  let d := (proofFamily (axiomImage A B)).a.hom
  let s := (S).sentenceInclusion
  let c := FirstOrderReflection.conclusion proofFamily (axiomImage A B)
  change x ∈ Set.range (((imageSubobject c).arrow).app j).toFun at hx
  rw [ForkPointImage.points_image] at hx
  obtain ⟨z, hz⟩ := hx
  refine ⟨((pullback.fst d s).app j).toFun z, ?_⟩
  rw [← hz]
  exact congrArg (fun k => k.toFun z) (NatTrans.congr_app (pullback.condition (f := d) (g := s)) j)

theorem axiom_leaves (j : WalkingSpan) (Q : (W j ⟶ (S).algebra.a.2) → Prop)
    (hp : ∀ v : W j ⟶ realization.obj (ForkDerivation.axiomDomain A),
      Q ((v ≫ labelInclusion A) ≫ NullaryInterpretation.atomFormula (S)))
    (hn : ∀ v : W j ⟶ realization.obj (ForkDerivation.axiomDomain B),
      Q (((v ≫ labelInclusion B) ≫ NullaryInterpretation.atomFormula (S)) ≫
        (S).negationConstructor))
    (z : Point ((axiomImage A B : Object).obj j)) :
    Q ((points j _).symm ((((axiomImage A B).arrow ≫ (S).sentenceInclusion).app j).toFun z)) := by
  let f := signedAxioms A B
  let a := ((axiomImage A B).arrow.app j).toFun z
  have h : a ∈ Set.range ((imageSubobject f).arrow.app j).toFun := ⟨z, rfl⟩
  rw [ForkPointImage.points_image] at h
  obtain ⟨w, hw⟩ := h
  change Q ((points j _).symm (((S).sentenceInclusion.app j).toFun a))
  rw [← hw, ← lift_comp, ← lift_comp]
  rcases coprod_cases j ((points j _).symm w) with ⟨v, hv⟩ | ⟨v, hv⟩
  · rw [hv]
    simpa only [f, signedAxioms, positive, Category.assoc, coprod.inl_desc_assoc,
      NullaryInterpretation.atomSentence_inclusion] using hp v
  · rw [hv]
    simpa only [f, signedAxioms, negative, Category.assoc, coprod.inr_desc_assoc,
      CategoricalSyntax.sentenceNegation_inclusion,
        NullaryInterpretation.atomSentence_inclusion_assoc]
      using hn v

end CategoricalEssentialIncompleteness.V46.ForkEndpointDerivations
