/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntacticFiniteDerivationsStandard
public import CategoricalEssentialIncompleteness.V46ForkFirstOrderApplication
public import CategoricalEssentialIncompleteness.V46NumericalNamedLiteralEquivalence
public import CategoricalEssentialIncompleteness.V46NumericalCoordinatesValues

/-! # Induction on endpoint derivations

At each component of the fork in Proposition 10.8, a point of the initial proof algebra
has a finite derivation in the numerical presentation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
open CategoricalEssentialIncompleteness.V46.SyntacticLists
namespace CategoricalEssentialIncompleteness.V46.ForkEndpointDerivations
open NumericalTuples (Point)
local notation "E" => NumericalNamed.literalEquivalence
local notation "K" => NumericalNamed.literalEquivalence.inverse
local notation "M" => SyntacticLists.F 𝗧𝗔 ℕ

def pointChart (X : NumericalTuples.Object) : Point X ≃ Obj 𝗧𝗔 ℕ ((K).obj X) :=
  (NumericalUnderlying.functor.mapIso
    ((E).counitIso.app X).symm).toEquiv.trans
  (NumericalUnderlying.functor.mapIso
    (NumericalCoordinates.predicatePresentationIso ((K).obj X))).toEquiv

theorem pointChart_natural {X Y : NumericalTuples.Object} (f : X ⟶ Y) (x : Point X) :
    pointChart Y (f.toFun x) = (M).map ((K).map f) (pointChart X x) := by
  have hn := congrArg (fun k => k.toFun x) ((E).counitIso.inv.naturality f)
  change ((E).counitIso.app Y).inv.toFun (f.toFun x) =
    ((E).functor.map ((K).map f)).toFun (((E).counitIso.app X).inv.toFun x) at hn
  change (NumericalCoordinates.predicatePresentationIso ((K).obj Y)).hom.toFun
    (((E).counitIso.app Y).inv.toFun (f.toFun x)) = _
  rw [hn]
  exact NumericalCoordinates.predicatePresentationIso_natural_apply _ _

variable {F : NumericalTuples.Object} {n : ℕ} (R : RulePresentation F n)

abbrev codedRules := FiniteRuleTransport.mappedRules (K) R

/-- Every point of a numerical finite-rule proof algebra yields an external finite derivation. -/
theorem finite_derivation (A : Endofunctor.Algebra R.inference) (hA : IsInitial A)
    (p : Point A.a.left) :
    SyntacticFiniteDerivations.Derives 𝗧𝗔 ℕ (codedRules R) (pointChart F (A.a.hom.toFun p)) := by
  let J := Over.postEquiv F (E).symm
  let iso : R.inference ⋙ J.functor ≅ J.functor ⋙ (codedRules R).inference :=
    FiniteInferenceEvaluation.comparison (K) R
  let initial := AlgebraTransport.initial J iso A hA
  let u := (initial.to (SyntacticDerivation.derivationAlgebra 𝗧𝗔 (codedRules R))).f
  apply (SyntacticFiniteDerivations.standard_iff 𝗧𝗔 (codedRules R) _).mpr
  refine ⟨(M).map u.left (pointChart _ p), ?_⟩
  rw [pointChart_natural]
  exact (M).map_comp_apply _ _ _ |>.symm |>.trans
    (congrArg (fun k => (M).map k (pointChart _ p)) (Over.w u))

open SyntacticDerivation.StandardInduction

/-- External induction for a numerical presentation of axioms and unary and binary rules. -/
theorem conclusion_induction {F : NumericalTuples.Object} (R : RulePresentation F 2)
    (A : Endofunctor.Algebra R.inference) (hA : IsInitial A)
    (Q : Point F → Prop)
    (h₀ : ∀ z : Point (R.instances 0), Q ((R.conclusion 0).toFun z))
    (h₁ : ∀ z : Point (R.instances 1), Q ((R.premises 1).toFun z) →
      Q ((R.conclusion 1).toFun z))
    (h₂ : ∀ z : Point (R.instances 2), Q ((R.premises 2 ≫ (prod.fst : F ⨯ F ⟶ F)).toFun z) →
      Q ((R.premises 2 ≫ (prod.snd : F ⨯ F ⟶ F)).toFun z) → Q ((R.conclusion 2).toFun z))
    (p : Point A.a.left) : Q (A.a.hom.toFun p) := by
  have derive := finite_derivation R A hA p
  let P (v : Obj 𝗧𝗔 ℕ ((K).obj F)) := Q ((pointChart F).symm v)
  suffices P (pointChart F (A.a.hom.toFun p)) by simpa [P] using this
  generalize pointChart F (A.a.hom.toFun p) = φ at derive ⊢
  induction derive with
  | node i r _ ih =>
    obtain ⟨z, rfl⟩ := (pointChart (R.instances i)).surjective r
    change P ((M).map ((K).map (R.conclusion i)) (pointChart _ z))
    rw [← pointChart_natural]
    change Q ((pointChart F).symm (pointChart F _))
    rw [Equiv.symm_apply_apply]
    fin_cases i
    · exact h₀ z
    · apply h₁ z
      have h := ih (0 : Fin 1)
      change P ((M).map (((K).map (R.premises 1) ≫ _) ≫ finiteChild 𝗧𝗔 _ 1 0)
        (pointChart _ z)) at h
      erw [finiteChild_one, FiniteRuleTransport.powerIso_one, Category.comp_id, Category.comp_id,
        ← pointChart_natural] at h
      change Q ((pointChart F).symm ((pointChart F) _)) at h
      rwa [Equiv.symm_apply_apply] at h
    · apply h₂ z
      · have h := ih (0 : Fin 2)
        change P ((M).map (((K).map (R.premises 2) ≫ _) ≫ finiteChild 𝗧𝗔 _ 2 0)
          (pointChart _ z)) at h
        erw [finiteChild_two_zero,FiniteRuleTransport.powerIso_two, Category.assoc,
          prodComparison_fst, ← Functor.map_comp, ← pointChart_natural] at h
        simpa [P] using h
      · have h := ih (1 : Fin 2)
        change P ((M).map (((K).map (R.premises 2) ≫ _) ≫ finiteChild 𝗧𝗔 _ 2 1)
          (pointChart _ z)) at h
        erw [finiteChild_two_one,FiniteRuleTransport.powerIso_two, Category.assoc,
          prodComparison_snd, ← Functor.map_comp, ← pointChart_natural] at h
        simpa [P] using h

open CategoricalEssentialIncompleteness.LocalConnectedness
open ForkDerivation.Diagram ForkFirstOrderErasure ForkErasureClosure
open ForkInternalIncompleteness (A B)
local notation "S" => firstOrder
local notation "V" => ForkFirstOrderFormula.numbers

abbrev evaluate (j : WalkingSpan) := InitialRuleDiagrams.evaluation (C := NumericalTuples.Object) j

theorem copair_cases {X Y Z : Object} (j : WalkingSpan) (f : X ⟶ Z) (g : Y ⟶ Z)
    (Q : Point (Z.obj j) → Prop)
    (hf : ∀ x : Point (X.obj j), Q ((f.app j).toFun x))
    (hg : ∀ y : Point (Y.obj j), Q ((g.app j).toFun y))
    (z : Point ((X ⨿ Y).obj j)) : Q (((coprod.desc f g).app j).toFun z) := by
  let G := evaluate j ⋙ NumericalUnderlying.functor
  have h := isColimitOfHasBinaryCoproductOfPreservesColimit G X Y
  have hc := (Types.binaryCofan_isColimit_iff _).mp ⟨h⟩
  have hz := (Set.eq_univ_iff_forall.mp hc.2.2.sup_eq_top) z
  rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · change Q (G.map (coprod.desc f g) (G.map (coprod.inl : X ⟶ X ⨿ Y) x))
    rw [← Functor.map_comp_apply, coprod.inl_desc]
    exact hf x
  · change Q (G.map (coprod.desc f g) (G.map (coprod.inr : Y ⟶ X ⨿ Y) y))
    rw [← Functor.map_comp_apply, coprod.inr_desc]
    exact hg y

abbrev endpointRules := (S).logicalRules (axiomImage A B).arrow

/-- External induction on the conclusions of the original first-order proof diagram. -/
theorem proof_induction (j : WalkingSpan) (Q : Point (formulas.obj j) → Prop)
    (hlogical : ∀ z, Q (((S).logicalAxioms.app j).toFun z))
    (haxioms : ∀ z, Q ((((axiomImage A B).arrow ≫ (S).sentenceInclusion).app j).toFun z))
    (hgeneralization : ∀ z : Point (((V) ⨯ formulas).obj j),
      Q (((prod.snd : (V) ⨯ formulas ⟶ formulas).app j).toFun z) →
      Q (((S).quantifierConstructor.app j).toFun z))
    (hmodusPonens : ∀ z : Point ((formulas ⨯ formulas).obj j),
      Q (((prod.fst : formulas ⨯ formulas ⟶ formulas).app j).toFun z) →
      Q (((S).implicationConstructor.app j).toFun z) →
      Q (((prod.snd : formulas ⨯ formulas ⟶ formulas).app j).toFun z)) :
    ∀ p : Point (((proofFamily (axiomImage A B)).a.left).obj j),
      Q ((((proofFamily (axiomImage A B)).a.hom).app j).toFun p) := by
  let R := InitialRuleDiagrams.rules endpointRules j
  apply conclusion_induction R (NumericalDiagramDerivations.componentAlgebra endpointRules j)
    (NumericalDiagramDerivations.componentInitial endpointRules j) Q
  · exact copair_cases j _ _ Q hlogical haxioms
  · exact hgeneralization
  · intro z
    change Q ((((evaluate j).map (prod.lift prod.fst (S).implicationConstructor) ≫
      (FiniteRuleTransport.powerIso (evaluate j) formulas 2).hom) ≫ prod.fst).toFun z) →
      Q ((((evaluate j).map (prod.lift prod.fst (S).implicationConstructor) ≫
      (FiniteRuleTransport.powerIso (evaluate j) formulas 2).hom) ≫ prod.snd).toFun z) → _
    erw [FiniteRuleTransport.powerIso_two, Category.assoc, prodComparison_fst, Category.assoc,
      prodComparison_snd, ← Functor.map_comp, prod.lift_fst, ← Functor.map_comp, prod.lift_snd]
    exact hmodusPonens z


end CategoricalEssentialIncompleteness.V46.ForkEndpointDerivations
