/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46ArithmeticPairedProofComparison
public import CategoricalEssentialIncompleteness.V46PairedDerivationNodeValues

/-! # Effective relabelling of the paired arithmetic proof constructors

Over the comparison of the formula objects, the isomorphism changes a rule label
by the specified label isomorphism and applies itself to each ordered child.
-/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
namespace CategoricalEssentialIncompleteness.V46.NumericalArithmetic.PairedProofComparison
open Coordinates RuleParameters SyntacticDerivation
local notation "K" => numericalInterpretation
variable (Γ : Carrier)
local notation "R" => Rules.rules Γ
local notation "Q" => Rules.originalRules Γ
local notation "S" => RuleComparison.targetRules Γ

def sourceOver : (NumericalDerivation.codeAlgebra R).a ≅ Over.mk (numericalConclusion Γ) :=
  Over.isoMk (NumericalDerivation.PairedCodes.iso R) (NumericalDerivation.PairedCodes.iso_conclusion R)

def sourceAlgebra : Endofunctor.Algebra (R).inference where
  a := Over.mk (numericalConclusion Γ)
  str := (R).inference.map (sourceOver Γ).inv ≫ (NumericalDerivation.codeAlgebra R).str ≫ (sourceOver Γ).hom

def sourceAlgebraIso : NumericalDerivation.codeAlgebra R ≅ sourceAlgebra Γ :=
  Endofunctor.Algebra.isoMk (sourceOver Γ) (by simp [sourceAlgebra,← Functor.map_comp_assoc])

abbrev targetAlgebra := NumericalDerivationInterpretation.mappedAlgebra Q (RecursiveCodes.treeAlgebra 𝗣𝗔 Q)

def interpretedAlgebraIso :
    NumericalDerivationInterpretation.mappedAlgebra Q (derivationAlgebra 𝗣𝗔 Q) ≅ targetAlgebra Γ :=
  Endofunctor.Algebra.isoMk
    ((NumericalDerivationInterpretation.overFunctor Q).mapIso (RecursiveCodes.overIso 𝗣𝗔 Q))
    ((AlgebraEvaluation.hom_condition_iff (NumericalDerivationInterpretation.overFunctor Q)
      (NumericalDerivationInterpretation.comparison Q) _ _ _).mpr
        (congrArg (NumericalDerivationInterpretation.overFunctor Q).map (RecursiveCodes.algebraIso 𝗣𝗔 Q).hom.h))

def targetAlgebraIso : NumericalDerivation.codeAlgebra S ≅ targetAlgebra Γ :=
  NumericalDerivationInterpretation.interpretationAlgebraIso Q ≪≫ interpretedAlgebraIso Γ

def constructor {J : NumericalTuples.Object} {N : ℕ} (P : RulePresentation J N)
    (A : Endofunctor.Algebra P.inference) (i : Fin (N+1)) : P.ruleObject A.a i ⟶ A.a.left :=
  Sigma.ι (P.ruleObject A.a) i ≫ A.str.left

private theorem map_constructor {J : NumericalTuples.Object} {N : ℕ} (P : RulePresentation J N)
    {A B : Endofunctor.Algebra P.inference} (h : A ⟶ B) (i : Fin (N+1)) :
    P.ruleMap h.f i ≫ constructor P B i = constructor P A i ≫ h.f.left := by
  have e := congrArg (fun f => Sigma.ι (P.ruleObject A.a) i ≫ f.left) h.h
  change Sigma.ι _ i ≫ Limits.Sigma.map _ ≫ B.str.left = Sigma.ι _ i ≫ A.str.left ≫ h.f.left at e
  simpa only [constructor,Category.assoc,Sigma.ι_map_assoc] using e

def inputs {J : NumericalTuples.Object} {N : ℕ} (P : RulePresentation J N)
    {X Y : Over J} (e : X ≅ Y) (i : Fin (N+1)) : P.ruleObject X i ≅ P.ruleObject Y i where
  hom := P.ruleMap e.hom i
  inv := P.ruleMap e.inv i
  hom_inv_id := by rw [← P.ruleMap_comp,Iso.hom_inv_id,P.ruleMap_id]
  inv_hom_id := by rw [← P.ruleMap_comp,Iso.inv_hom_id,P.ruleMap_id]

def wordInputs (i : Fin 3) :
    (R).ruleObject (NumericalDerivation.codeAlgebra R).a i ≅ (S).ruleObject (NumericalDerivation.codeAlgebra S).a i :=
  ⟨RuleComparison.inputComparison Γ i,RuleComparison.inputComparisonInverse Γ i,
    RuleComparison.input_forward_inverse Γ i,RuleComparison.input_inverse_forward Γ i⟩

def matchedInputs (i : Fin 3) : (R).ruleObject (sourceAlgebra Γ).a i ≅ (S).ruleObject (targetAlgebra Γ).a i :=
  (inputs R ((Endofunctor.Algebra.forget _).mapIso (sourceAlgebraIso Γ)) i).symm ≪≫ wordInputs Γ i ≪≫
    inputs S ((Endofunctor.Algebra.forget _).mapIso (targetAlgebraIso Γ)) i

private theorem full_hom :
    (sourceAlgebraIso Γ).inv.f.left ≫ (RuleComparison.proofIso Γ).hom ≫ (targetAlgebraIso Γ).hom.f.left =
    (fullIso Γ).hom := by
  change (NumericalDerivation.PairedCodes.iso R).inv ≫ (RuleComparison.proofIso Γ).hom ≫
       ((NumericalDerivationInterpretation.interpretationCodeIso Q).hom ≫ (K).map (RecursiveCodes.wordIso 𝗣𝗔 Q).hom) = _
  simp only [fullIso,ProofComparison.fullIso,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc]

theorem matchedInputs_label (i : Fin 3) :
    (matchedInputs Γ i).hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (RuleComparison.labelIso Γ i).hom := by
  change ((R).ruleMap (sourceAlgebraIso Γ).inv.f i ≫ RuleComparison.inputComparison Γ i ≫ (S).ruleMap (targetAlgebraIso Γ).hom.f i) ≫ _ = _
  simp only [Category.assoc,RulePresentation.ruleMap_fst,RuleComparison.input_label,RulePresentation.ruleMap_fst_assoc]

theorem matchedInputs_children (i : Fin 3) :
    (matchedInputs Γ i).hom ≫ pullback.snd _ _ = pullback.snd _ _ ≫ finitePowerMap (fullIso Γ).hom i.val := by
  change ((R).ruleMap (sourceAlgebraIso Γ).inv.f i ≫ RuleComparison.inputComparison Γ i ≫
    (S).ruleMap (targetAlgebraIso Γ).hom.f i) ≫ _ = _
  simp only [Category.assoc,RulePresentation.ruleMap_snd,RuleComparison.input_children_assoc,
    RulePresentation.ruleMap_snd_assoc,← finitePowerMap_comp,full_hom]

private theorem compose_branches {A B C D W X Y Z : NumericalTuples.Object}
    {f : A ⟶ W} {g : B ⟶ X} {h : C ⟶ Y} {l : D ⟶ Z}
    {u : A ⟶ B} {v : B ⟶ C} {w : C ⟶ D} {u' : W ⟶ X} {v' : X ⟶ Y} {w' : Y ⟶ Z}
    (hu : u ≫ g = f ≫ u') (hv : v ≫ h = g ≫ v') (hw : w ≫ l = h ≫ w')
    {r : W ⟶ Z} (hr : u' ≫ v' ≫ w' = r) :
    (u ≫ v ≫ w) ≫ l = f ≫ r := by
  rw [← hr]
  rw [Category.assoc,Category.assoc,hw,← Category.assoc v,hv,Category.assoc,
    ← Category.assoc u,hu,Category.assoc]

private theorem source_constructor_comparison (i : Fin 3) :
    (R).ruleMap (sourceAlgebraIso Γ).inv.f i ≫ constructor R (NumericalDerivation.codeAlgebra R) i =
      constructor R (sourceAlgebra Γ) i ≫ (sourceAlgebraIso Γ).inv.f.left :=
  map_constructor R (sourceAlgebraIso Γ).inv i

private theorem word_constructor_comparison (i : Fin 3) :
    RuleComparison.inputComparison Γ i ≫ constructor S (NumericalDerivation.codeAlgebra S) i =
      constructor R (NumericalDerivation.codeAlgebra R) i ≫ (RuleComparison.proofIso Γ).hom :=
  (RuleComparison.branch_constructor Γ i).trans (Category.assoc
    (Sigma.ι ((R).ruleObject (NumericalDerivation.codeAlgebra R).a) i)
    (NumericalDerivation.codeAlgebra R).str.left (RuleComparison.proofIso Γ).hom).symm

private theorem target_constructor_comparison (i : Fin 3) :
    (S).ruleMap (targetAlgebraIso Γ).hom.f i ≫ constructor S (targetAlgebra Γ) i =
      constructor S (NumericalDerivation.codeAlgebra S) i ≫ (targetAlgebraIso Γ).hom.f.left :=
  map_constructor S (targetAlgebraIso Γ).hom i

theorem relabel_constructor (i : Fin 3) :
    (matchedInputs Γ i).hom ≫ constructor S (targetAlgebra Γ) i =
      constructor R (sourceAlgebra Γ) i ≫ (fullIso Γ).hom :=
  compose_branches (source_constructor_comparison Γ i) (word_constructor_comparison Γ i)
    (target_constructor_comparison Γ i) (full_hom Γ)

private theorem inverse_branch {A B X Y : NumericalTuples.Object} (e : A ≅ B) (r : X ≅ Y)
    (s : A ⟶ X) (t : B ⟶ Y) (h : e.hom ≫ t = s ≫ r.hom) : e.inv ≫ s = t ≫ r.inv := by
  have hc := congrArg (fun f => e.inv ≫ f ≫ r.inv) h
  simpa only [Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id,Category.comp_id] using hc.symm

theorem inverse_relabel_constructor (i : Fin 3) :
    (matchedInputs Γ i).inv ≫ constructor R (sourceAlgebra Γ) i =
      constructor S (targetAlgebra Γ) i ≫ (fullIso Γ).inv :=
  inverse_branch (matchedInputs Γ i) (fullIso Γ) (constructor R (sourceAlgebra Γ) i)
    (constructor S (targetAlgebra Γ) i) (relabel_constructor Γ i)

end CategoricalEssentialIncompleteness.V46.NumericalArithmetic.PairedProofComparison
