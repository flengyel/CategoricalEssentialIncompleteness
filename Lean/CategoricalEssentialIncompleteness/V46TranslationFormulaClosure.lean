/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46TranslationGalois
public import CategoricalEssentialIncompleteness.V46RuleClosureFactors

/-! # Rule closure under inverse image of a logical translation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.FirstOrderPresentation.Translation
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {V : D} {P Q : FirstOrderPresentation V} (σ : Translation P Q)

omit [FinitaryExtensive D] in
theorem finitePower_monic {X Y : D} (f : X ⟶ Y) [Mono f] (n : ℕ) : Mono (finitePowerMap f n) := by
  induction n with
  | zero => change Mono (𝟙 (⊤_ D)); infer_instance
  | succ n ih =>
    cases n with
    | zero => exact inferInstanceAs (Mono f)
    | succ n =>
      change Mono (prod.map (finitePowerMap f (n+1)) f)
      exact prod.map_mono _ _

def powerSubobject {Y : D} (C : Subobject Y) (n : ℕ) : Subobject (finitePower Y n) :=
  letI := finitePower_monic C.arrow n
  Subobject.mk (finitePowerMap C.arrow n)

/-- Closure gives the printed subobject inequality on every object of rule labels. -/
theorem rulePremise_le_conclusion {Y : D} {N : ℕ} (R : RulePresentation Y N)
    (C : Subobject Y) (h : ClosedUnder R.inference C.arrow) (n : Fin (N+1)) :
    (Subobject.pullback (R.premises n)).obj (powerSubobject C n.val) ≤
      (Subobject.pullback (R.conclusion n)).obj C := by
  let B := (Subobject.pullback (R.premises n)).obj (powerSubobject C n.val)
  have hs : (powerSubobject C n.val).Factors (B.arrow ≫ R.premises n) :=
    (pullback_factors_iff _ _ _).mp (Subobject.factors_self B)
  let _ := finitePower_monic C.arrow n.val
  obtain ⟨g,hg⟩ := (Subobject.mk_factors_iff (finitePowerMap C.arrow n.val) _).mp hs
  apply Subobject.le_of_factors
  apply (pullback_factors_iff _ _ _).mpr
  exact (RuleClosureFactors.closed_iff R C).mp h n B.arrow g hg.symm

/-- Pullback of a target rule inequality along its actual map of rule instances. -/
theorem rulePremise_le_after_translation {Y Z : D} {N : ℕ}
    {R : RulePresentation Y N} {S : RulePresentation Z N} (τ : R.Translation S)
    (C : Subobject Z) (hc : ClosedUnder S.inference C.arrow) (n : Fin (N+1)) :
    let E := (Subobject.pullback τ.formula).obj C
    (Subobject.pullback (R.premises n)).obj (powerSubobject E n.val) ≤
      (Subobject.pullback (R.conclusion n)).obj E := by
  let E := (Subobject.pullback τ.formula).obj C
  apply rulePremise_le_conclusion R E _ n
  have hr := τ.closed_pullback C.arrow hc
  let q := pullback.snd C.arrow τ.formula
  have hq : E = Subobject.mk q := Subobject.pullback_obj τ.formula C
  let e : Over.mk q ≅ Over.mk (Subobject.mk q).arrow :=
    Over.isoMk (Subobject.underlyingIso q).symm (Subobject.underlyingIso_arrow q)
  obtain ⟨a⟩ := hr
  rw [hq]
  exact ⟨R.inference.map e.inv ≫ a ≫ e.hom⟩

omit [FinitaryExtensive D] in
/-- In arity zero the object of admissible labels is the whole rule object. -/
theorem nullary_premise_top {Y : D} {N : ℕ} (R : RulePresentation Y N) (C : Subobject Y) :
    (Subobject.pullback (R.premises 0)).obj (powerSubobject C 0) = ⊤ := by
  have h : powerSubobject C 0 = ⊤ := by
    exact (Subobject.top_eq_id (⊤_ D)).symm
  rw [h,Subobject.pullback_top]

/-- The inverse image of the target formula closure contains the entire source formula closure. -/
theorem formulaTheory_inverse_image (T : Q.Theories) :
    FirstOrderReflection.formulaTheory P.proofs ((Subobject.pullback σ.sentence).obj T.val) ≤
      (Subobject.pullback σ.formula).obj (FirstOrderReflection.formulaTheory Q.proofs T.val) := by
  let A := (Subobject.pullback σ.sentence).obj T.val
  let m := image.ι (Q.proofs T.val).a.hom
  let τ := σ.rulesMap A T.val (Subobject.pullbackπ σ.sentence T.val)
    (Subobject.isPullback σ.sentence T.val).w
  have hc := τ.closed_pullback m (FirstOrderReflection.formula_closed Q.proofs Q.initial T.val)
  obtain ⟨w,hw⟩ := (firstOrder_least_image P.syntaxData.logicalAxioms P.syntaxData.sentenceInclusion
    A.arrow P.syntaxData.quantifierConstructor P.syntaxData.implicationConstructor
    (P.proofs A) (P.initial A)).2 (pullback.snd m σ.formula) hc
  change Subobject.mk (image.ι (P.proofs A).a.hom) ≤
    (Subobject.pullback σ.formula).obj (Subobject.mk m)
  rw [Subobject.pullback_obj_mk (IsPullback.of_hasPullback m σ.formula)]
  exact Subobject.mk_le_mk_of_comm w hw

/-- Restriction of this inverse image to source sentences is exactly the stated axiom subobject. -/
theorem sentence_pullback_formula_inverse (T : Q.Theories) :
    (Subobject.pullback P.syntaxData.sentenceInclusion).obj
      ((Subobject.pullback σ.formula).obj (FirstOrderReflection.formulaTheory Q.proofs T.val)) =
        (Subobject.pullback σ.sentence).obj T.val := by
  rw [← Subobject.pullback_comp,σ.sentences,Subobject.pullback_comp,
    ← FirstOrderReflection.generated_eq_pullback Q.proofs T.val,T.property]

/-- The printed inverse image argument first uses formula closure, and then axiom introduction. -/
theorem inverse_closed_by_formulaTheory (T : Q.Theories) :
    FirstOrderReflection.generated P.proofs ((Subobject.pullback σ.sentence).obj T.val) =
      (Subobject.pullback σ.sentence).obj T.val := by
  apply le_antisymm _ (FirstOrderReflection.extensive P.proofs _)
  rw [FirstOrderReflection.generated_eq_pullback]
  exact ((Subobject.pullback P.syntaxData.sentenceInclusion).monotone (formulaTheory_inverse_image σ T)).trans_eq
    (sentence_pullback_formula_inverse σ T)

end CategoricalEssentialIncompleteness.V46.FirstOrderPresentation.Translation
