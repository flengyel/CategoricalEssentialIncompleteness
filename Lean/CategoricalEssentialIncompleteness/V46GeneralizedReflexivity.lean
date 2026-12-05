/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46NullaryLogicalPoint
public import CategoricalEssentialIncompleteness.V46CategoricalDeletionLaws
public import CategoricalEssentialIncompleteness.V46CategoricalFreeVariableLaws
public import CategoricalEssentialIncompleteness.V46DerivationFiniteSupport

/-! # The universal closure of reflexivity at a variable

The equality axiom at a variable gives a nullary derivation. Applying the unary
generalization rule produces the closed sentence of Corollary 8.10.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.GeneralizedReflexivity
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {V Z : D} {σ π : ℕ → D} {d : ℕ} (S : CategoricalSyntax V σ π d) (x : Z ⟶ V)

def body : Z ⟶ S.algebra.a.2 := x ≫ S.variableConstructor ≫ S.hilbertReflexivity

def formula : Z ⟶ S.algebra.a.2 := prod.lift x (body S x) ≫ S.quantifierConstructor

def instanceLabel : Z ⟶ S.logicalParameters := x ≫ S.variableConstructor ≫ coprod.inr ≫ coprod.inl

theorem instanceLabel_formula : instanceLabel S x ≫ S.logicalAxioms = body S x := by
  simp only [instanceLabel, body, CategoricalSyntax.logicalAxioms, Category.assoc, coprod.inl_desc,
    coprod.inr_desc]

private theorem singleton_append {W : D} (L : StableListAlgebra V) (v : W ⟶ V) :
    prod.lift (v ≫ L.singleton) (v ≫ L.singleton) ≫ L.append =
      prod.lift v (v ≫ L.singleton) ≫ L.algebra.cons := by
  unfold StableListAlgebra.append
  rw [← Category.assoc, prod.comp_lift, prod.lift_snd, prod.lift_fst]
  have he : v ≫ L.singleton = prod.lift v (terminal.from W ≫ L.algebra.nil) ≫ L.algebra.cons := by
    simp only [StableListAlgebra.singleton, prod.comp_lift_assoc, terminal.comp_from_assoc,
      Category.comp_id]
  change prod.lift (v ≫ L.singleton) (v ≫ L.singleton) ≫ L.appendParameterValue = _
  conv_lhs => arg 1; arg 2; rw [he]
  rw [L.appendParameterValue_cons, L.appendParameterValue_nil]

private theorem branch_true {W A : D} (f g : W ⟶ A) : Two.branch (Two.constant W true) f g = g := by
  simpa using Two.comp_branch (Two.constant W true) f g (𝟙 W) true (by simp)

theorem formula_closed : formula S x ≫ S.formulaOccurrences = terminal.from Z ≫ S.lists.algebra.nil := by
  have h : prod.lift x (x ≫ S.lists.singleton) ≫ S.lists.deletion S.decidableVariables =
      terminal.from Z ≫ S.lists.algebra.nil := by
    simp only [StableListAlgebra.singleton, prod.comp_lift_assoc, terminal.comp_from_assoc,
      Category.comp_id, StableListAlgebra.deletion_cons_general, StableListAlgebra.deletion_nil_general,
      (S.decidableVariables.test_true_iff x x).mpr rfl, branch_true]
  simp only [formula, body, CategoricalSyntax.hilbertReflexivity, Category.assoc,
    CategoricalSyntax.quantifier_occurrences, prod.lift_map_assoc, Category.comp_id,
    CategoricalSyntax.equality_occurrences,
    prod.comp_lift_assoc, CategoricalSyntax.variable_occurrences, singleton_append,
    StableListAlgebra.deletion_cons_general, (S.decidableVariables.test_true_iff x x).mpr rfl,
    branch_true, h]

def sentence : Z ⟶ S.sentenceObject :=
  pullback.lift (formula S x) (terminal.from Z) (formula_closed S x)

@[reassoc] theorem sentence_inclusion : sentence S x ≫ S.sentenceInclusion = formula S x :=
  pullback.lift_fst _ _ _

section Derivation
variable {L Fm Sent V' : D} (logical : L ⟶ Fm) (j : Sent ⟶ Fm)
variable (all : V' ⨯ Fm ⟶ Fm) (imp : Fm ⨯ Fm ⟶ Fm)
variable (proofs : ∀ A : Subobject Sent, Endofunctor.Algebra (firstOrderRules logical j A.arrow all imp).inference)
variable (variablePoint : Z ⟶ V') (axiomPoint : Z ⟶ L) (s : Z ⟶ Sent)
variable (hs : prod.lift variablePoint (axiomPoint ≫ logical) ≫ all = s ≫ j)
include hs in
theorem factors (U : FirstOrderReflection.Theory proofs) :
    ∃ point : Z ⟶ (U.val : D), point ≫ U.val.arrow = s := by
  let R := firstOrderRules logical j U.val.arrow all imp
  let B := proofs U.val
  let p := axiomPoint ≫ coprod.inl ≫ R.nullaryToProof B
  have hp : p ≫ B.a.hom = axiomPoint ≫ logical := by
    simp only [p, Category.assoc, RulePresentation.nullaryToProof_conclusion]
    change axiomPoint ≫ coprod.inl ≫ coprod.desc _ _ = _
    rw [coprod.inl_desc]
  let u : Z ⟶ R.ruleObject B.a 1 :=
    pullback.lift (prod.lift variablePoint (axiomPoint ≫ logical)) p (by
      change prod.lift _ _ ≫ prod.snd = p ≫ B.a.hom
      rw [prod.lift_snd, hp])
  let q := u ≫ DerivationFiniteSupport.ruleConstructor R B 1
  have hq : q ≫ B.a.hom = s ≫ j := by
    change (u ≫ Sigma.ι _ (1 : Fin 3) ≫ B.str.left) ≫ B.a.hom = _
    rw [Category.assoc, Category.assoc, Over.w B.str]
    change u ≫ Sigma.ι _ (1 : Fin 3) ≫ Sigma.desc _ = _
    rw [Sigma.ι_comp_desc]
    change u ≫ pullback.fst _ _ ≫ all = _
    rw [← Category.assoc, pullback.lift_fst]
    exact hs
  let r := pullback.lift q s hq
  let A := FirstOrderReflection.generated proofs U.val
  refine ⟨(r ≫ factorThruImageSubobject (FirstOrderReflection.conclusion proofs U.val)) ≫
    Subobject.ofLE A U.val U.property.le, ?_⟩
  rw [Category.assoc, Subobject.ofLE_arrow]
  change (r ≫ factorThruImageSubobject _) ≫ (imageSubobject _).arrow = _
  rw [Category.assoc, imageSubobject_arrow_comp]
  exact pullback.lift_snd _ _ _
end Derivation
end CategoricalEssentialIncompleteness.V46.GeneralizedReflexivity
