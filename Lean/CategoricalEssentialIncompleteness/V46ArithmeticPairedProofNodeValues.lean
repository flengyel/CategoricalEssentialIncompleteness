/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46ArithmeticPairedProofConstructors
public import CategoricalEssentialIncompleteness.V46NumericalPairedNodeValues

/-! # Numerical labels and ordered children at the two arithmetic constructors -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
namespace CategoricalEssentialIncompleteness.V46.NumericalArithmetic.PairedProofComparison
open SyntacticLists SyntacticDerivation
local notation "K" => numericalInterpretation
variable (Γ : Carrier)
local notation "R" => Rules.rules Γ
local notation "Q" => Rules.originalRules Γ
local notation "S" => RuleComparison.targetRules Γ
local notation "C" => NumericalDerivation.PairedCodes.codeConstructor
local notation "P" => NumericalDerivation.PairedCodes.rules R
local notation "A" => RecursiveCodes.treeAlgebra 𝗣𝗔 Q

def sourceWordInput (i : Fin 3) := (R).ruleMap (sourceAlgebraIso Γ).inv.f i
def sourceCoordinates (i : Fin 3) := sourceWordInput Γ i ≫ (NumericalDerivation.PairedCodes.inputCoordinates R i).hom

theorem source_constructor (i : Fin 3) :
    constructor R (sourceAlgebra Γ) i = sourceWordInput Γ i ≫ C R i ≫ (NumericalDerivation.PairedCodes.iso R).hom := by
  change Sigma.ι _ i ≫ (Limits.Sigma.map ((R).ruleMap (sourceOver Γ).inv) ≫
    (NumericalDerivation.codeAlgebra R).str.left ≫ (NumericalDerivation.PairedCodes.iso R).hom) = _
  rw [Sigma.ι_map_assoc]
  simp only [sourceWordInput,NumericalDerivation.PairedCodes.codeConstructor,Category.assoc]
  rfl

theorem source_node (i : Fin 3) (u : NumericalTuples.Point ((R).ruleObject (sourceAlgebra Γ).a i)) :
    ((constructor R (sourceAlgebra Γ) i).toFun u).val =
      RecursiveCodes.node i.val (NumericalTuples.code ((R).instances i).dimension
        ((pullback.fst ((R).premises i) (finitePowerMap (sourceAlgebra Γ).a.hom i.val)).toFun u).val)
        (fun k => ((F 𝗧𝗔 ℕ).map (RecursiveCodes.inputChild 𝗧𝗔 P _ i k)
          ((sourceCoordinates Γ i).toFun u)).val) := by
  rw [source_constructor]
  let v := (sourceWordInput Γ i).toFun u
  have h := NumericalDerivation.PairedCodes.constructor_value R i v
  rw [NumericalDerivation.PairedCodes.input_label_value] at h
  have hl := congrArg (fun f => f.toFun u) ((R).ruleMap_fst (sourceAlgebraIso Γ).inv.f i)
  change (pullback.fst ((R).premises i) (finitePowerMap (NumericalDerivation.codeAlgebra R).a.hom i.val)).toFun v =
    (pullback.fst ((R).premises i) (finitePowerMap (sourceAlgebra Γ).a.hom i.val)).toFun u at hl
  rw [hl] at h
  exact h

def targetCoordinates (i : Fin 3) := (NumericalDerivationInterpretation.inputIso Q (A).a i).inv

theorem target_constructor (i : Fin 3) :
    constructor S (targetAlgebra Γ) i = targetCoordinates Γ i ≫ (K).map (RecursiveCodes.treeConstructor 𝗣𝗔 Q i) := by
  let e := NumericalDerivationInterpretation.inputIso Q (A).a i
  apply (cancel_epi e.hom).mp
  have h := NumericalDerivationInterpretation.sumIso_iota Q (A).a i
  change e.hom ≫ Sigma.ι _ i ≫ (targetAlgebra Γ).str.left = e.hom ≫ e.inv ≫ _
  rw [Iso.hom_inv_id_assoc,NumericalDerivationInterpretation.mappedAlgebra_str_left,← Category.assoc,← h]
  simp only [Category.assoc,Iso.hom_inv_id_assoc,RecursiveCodes.treeConstructor,Functor.map_comp]

theorem target_node (i : Fin 3) (u : NumericalTuples.Point ((S).ruleObject (targetAlgebra Γ).a i)) :
    ((constructor S (targetAlgebra Γ) i).toFun u).val =
      RecursiveCodes.node i.val ((F 𝗣𝗔 ℕ).map (RecursiveCodes.inputRuleLabel 𝗣𝗔 Q (A).a i)
        ((targetCoordinates Γ i).toFun u)).val
        (fun k => ((F 𝗣𝗔 ℕ).map (RecursiveCodes.inputChild 𝗣𝗔 Q (A).a i k) ((targetCoordinates Γ i).toFun u)).val) := by
  rw [target_constructor]
  exact (congrArg Subtype.val (numericalInterpretation_value (RecursiveCodes.treeConstructor 𝗣𝗔 Q i)
    ((targetCoordinates Γ i).toFun u))).trans
      (RecursiveCodes.treeConstructor_value 𝗣𝗔 Q ℕ i ((targetCoordinates Γ i).toFun u))

def sourceLabel (i : Fin 3) := pullback.fst ((R).premises i) (finitePowerMap (sourceAlgebra Γ).a.hom i.val)
def targetLabel (i : Fin 3) := pullback.fst ((S).premises i) (finitePowerMap (targetAlgebra Γ).a.hom i.val)

theorem target_label (i : Fin 3) (u : NumericalTuples.Point ((S).ruleObject (targetAlgebra Γ).a i)) :
    ((F 𝗣𝗔 ℕ).map (RecursiveCodes.inputRuleLabel 𝗣𝗔 Q (A).a i) ((targetCoordinates Γ i).toFun u)).val =
      ((targetLabel Γ i).toFun u).val := by
  let e := NumericalDerivationInterpretation.inputIso Q (A).a i
  let g := RecursiveCodes.inputRuleLabel 𝗣𝗔 Q (A).a i
  have h : e.hom ≫ targetLabel Γ i = (K).map g := NumericalDerivationInterpretation.inputIso_fst Q (A).a i
  have k := congrArg (fun f => e.inv ≫ f) h
  have hh : e.inv ≫ (K).map g = targetLabel Γ i := by
    rw [Iso.inv_hom_id_assoc] at k
    exact k.symm
  exact (congrArg Subtype.val (numericalInterpretation_value g ((targetCoordinates Γ i).toFun u))).symm.trans
    (congrArg (fun f => (f.toFun u).val) hh)

/-- The program on a label takes the code of the tuple on the numerical side
to the scalar stored at the corresponding internal rule instance. -/
theorem relabel_node_label (i : Fin 3) (u : NumericalTuples.Point ((R).ruleObject (sourceAlgebra Γ).a i)) :
    ((F 𝗣𝗔 ℕ).map (RecursiveCodes.inputRuleLabel 𝗣𝗔 Q (A).a i)
      ((targetCoordinates Γ i).toFun ((matchedInputs Γ i).hom.toFun u))).val ∈
      RuleComparison.labelForward Γ i (NumericalTuples.code ((R).instances i).dimension ((sourceLabel Γ i).toFun u).val) := by
  apply (RuleComparison.labelForward_graph Γ i _ _).mpr
  refine ⟨(sourceLabel Γ i).toFun u,rfl,?_⟩
  have h := congrArg (fun f => (f.toFun u).val) (matchedInputs_label Γ i)
  exact h.symm.trans (target_label Γ i ((matchedInputs Γ i).hom.toFun u)).symm

private theorem invert_projection {X Y L L' : NumericalTuples.Object} (m : X ≅ Y) (e : L ≅ L')
    (p : X ⟶ L) (q : Y ⟶ L') (h : m.hom ≫ q = p ≫ e.hom) : m.inv ≫ p = q ≫ e.inv := by
  have h' := congrArg (fun f => m.inv ≫ f ≫ e.inv) h
  simpa only [Category.assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id,Category.comp_id] using h'.symm

theorem inverse_matchedInputs_label (i : Fin 3) :
    (matchedInputs Γ i).inv ≫ sourceLabel Γ i = targetLabel Γ i ≫ (RuleComparison.labelIso Γ i).inv :=
  invert_projection (matchedInputs Γ i) (RuleComparison.labelIso Γ i) (sourceLabel Γ i) (targetLabel Γ i)
    (matchedInputs_label Γ i)

theorem inverse_matchedInputs_children (i : Fin 3) :
    (matchedInputs Γ i).inv ≫ pullback.snd ((R).premises i) (finitePowerMap (sourceAlgebra Γ).a.hom i.val) =
      pullback.snd ((S).premises i) (finitePowerMap (targetAlgebra Γ).a.hom i.val) ≫
        finitePowerMap (fullIso Γ).inv i.val :=
  invert_projection (matchedInputs Γ i) (NumericalRuleRebase.powerIso (fullIso Γ) i.val)
    (pullback.snd ((R).premises i) (finitePowerMap (sourceAlgebra Γ).a.hom i.val))
    (pullback.snd ((S).premises i) (finitePowerMap (targetAlgebra Γ).a.hom i.val)) (matchedInputs_children Γ i)

theorem inverse_relabel_node_label (i : Fin 3) (u : NumericalTuples.Point ((S).ruleObject (targetAlgebra Γ).a i)) :
    NumericalTuples.code ((R).instances i).dimension ((sourceLabel Γ i).toFun ((matchedInputs Γ i).inv.toFun u)).val ∈
      RuleComparison.labelBackward Γ i (((F 𝗣𝗔 ℕ).map (RecursiveCodes.inputRuleLabel 𝗣𝗔 Q (A).a i)
        ((targetCoordinates Γ i).toFun u)).val) := by
  apply (RuleComparison.labelBackward_graph Γ i _ _).mpr
  refine ⟨(targetLabel Γ i).toFun u,(target_label Γ i u).symm,?_⟩
  have h := congrArg (fun f => f.toFun u) (inverse_matchedInputs_label Γ i)
  exact congrArg (fun x : NumericalTuples.Point ((R).instances i) => NumericalTuples.code ((R).instances i).dimension x.val) h.symm

end CategoricalEssentialIncompleteness.V46.NumericalArithmetic.PairedProofComparison
