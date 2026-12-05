/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneProgramExtension

/-! # Restriction idempotents and separators under theory extension

In Appendix D a possible separator consists of two complementary restriction
idempotents and two inclusions. All four pieces descend along the functor
which preserves the numerical representative of a printed morphism.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory CategoryTheory.CoprodStruct
open FailureOfComposition FailureOfComposition.TypedProgramCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
open PCategoryStruct (nearProd)
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.ProgramClasses
open PrintedObjectCoding

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]

/-- For each object of the normalized program category, the restriction idempotents
are order-isomorphic to the restriction idempotents of the number object. -/
def idempotentOrder (X : NormalizedCategory T) : Idem X ≃o Idem (omegaObject T) where
  toFun a := ⟨a.hom.hom,congrArg (fun f : X ⟶ X => f.hom) a.restriction⟩
  invFun a := ⟨InducedCategory.homMk a.hom,InducedCategory.hom_ext a.restriction⟩
  left_inv _ := Idem.ext (InducedCategory.hom_ext rfl)
  right_inv _ := Idem.ext rfl
  map_rel_iff' := ⟨fun h => InducedCategory.hom_ext h,fun h => congrArg (fun f : X ⟶ X => f.hom) h⟩

instance normalizedZeros : HasZeroMorphisms (NormalizedCategory T) where
  zero _ _ := ⟨InducedCategory.homMk 0⟩
  comp_zero _ _ := InducedCategory.hom_ext comp_zero
  zero_comp _ {_ _} _ := InducedCategory.hom_ext (zero_comp (C := CodedProgramCategory T))

instance normalizedRestrictionZero : RestrictionZero (NormalizedCategory T) where
  restrict_zero _ _ := InducedCategory.hom_ext (RestrictionZero.restrict_zero _ _)

instance normalizedJoins : BinaryJoins (NormalizedCategory T) where
  join {X} a b := (idempotentOrder T X).symm (idempotentOrder T X a ⊔ idempotentOrder T X b)
  le_left {X} _ _ := (idempotentOrder T X).le_symm_apply.mpr le_sup_left
  le_right {X} _ _ := (idempotentOrder T X).le_symm_apply.mpr le_sup_right
  least {X} _ _ _ ha hb := (idempotentOrder T X).symm_apply_le.mpr
    (sup_le ((idempotentOrder T X).monotone ha) ((idempotentOrder T X).monotone hb))

theorem complementary_iff (X : NormalizedCategory T) (c d : Idem X) :
    Complementary c d ↔ Complementary (idempotentOrder T X c) (idempotentOrder T X d) := by
  let v := idempotentOrder T X
  change Complementary c d ↔ Complementary (v c) (v d)
  constructor
  · intro h
    exact ⟨(v.map_inf c d).symm.trans ((congrArg v h.disjoint).trans v.map_bot),
      (v.map_sup c d).symm.trans ((congrArg v h.cover).trans v.map_top)⟩
  · intro h
    exact ⟨v.injective ((v.map_inf c d).trans (h.disjoint.trans v.map_bot.symm)),
      v.injective ((v.map_sup c d).trans (h.cover.trans v.map_top.symm))⟩

theorem inseparable_of_code (X : NormalizedCategory T) (a b : Idem X)
    (h : Inseparable (idempotentOrder T X a) (idempotentOrder T X b)) : Inseparable a b := by
  let v := idempotentOrder T X
  refine ⟨v.injective ((v.map_inf a b).trans (h.disjoint.trans v.map_bot.symm)),?_⟩
  rintro ⟨c,d,hc,ha,hb⟩
  exact h.no_separator ⟨v c,v d,(complementary_iff T X c d).mp hc,v.monotone ha,v.monotone hb⟩

variable (T' : ArithmeticTheory) [𝗣𝗔 ⪯ T'] [T ⪯ T']

def extensionIdempotent {X : NormalizedCategory T} (a : Idem X) : Idem ((extension T T').obj X) :=
  PreservesRestriction.mapIdem (F := extension T T') (extension_restriction T T') a

theorem image_idempotent (X : NormalizedCategory T) (a : Idem X) :
    idempotentOrder T' X (extensionIdempotent T T' a)=
      (SyntacticExtension.rangeFunctor T T').mapIdem (idempotentOrder T X a) :=
  Idem.ext rfl

/-- Both inequalities for a hypothetical separator survive the quotient. -/
theorem image_separator (X : NormalizedCategory T) (a b c d : Idem X)
    (hc : Complementary c d) (ha : a ≤ c) (hb : b ≤ d) :
    let q := extensionIdempotent T T' (X:=X)
    Complementary (q c) (q d) ∧ q a ≤ q c ∧ q b ≤ q d := by
  let Q := SyntacticExtension.rangeFunctor T T'
  have h := Q.map_complementary ((complementary_iff T X c d).mp hc)
  refine ⟨(complementary_iff T' X _ _).mpr ?_,(idempotentOrder T' X).le_iff_le.mp ?_,
    (idempotentOrder T' X).le_iff_le.mp ?_⟩
  · simpa only [image_idempotent] using h
  · simpa only [image_idempotent] using Q.map_mono ((idempotentOrder T X).monotone ha)
  · simpa only [image_idempotent] using Q.map_mono ((idempotentOrder T X).monotone hb)

abbrev number (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] : NormalizedCategory T := CodedObjectMembership.STObjectCode.omega

private theorem number_image (a : Idem (omegaObject T)) :
    idempotentOrder T' (number T') (extensionIdempotent T T' ((idempotentOrder T (number T)).symm a)) =
      (SyntacticExtension.rangeFunctor T T').mapIdem a := Idem.ext rfl

theorem diagonal_images (τ : nearProd (omegaObject T) (omegaObject T) ⟶ omegaObject T)
    (b : omegaObject T ≅ coprod (omegaObject T) (omegaObject T)) :
    let p := (idempotentOrder T (number T)).symm
    let r := idempotentOrder T' (number T')
    let q := extensionIdempotent T T' (X:=number T)
    let F := SyntacticExtension.functor T T'
    r (q (p (diagonal0 τ b)))=diagonal0 (F.map τ) (F.mapIso b) ∧
      r (q (p (diagonal1 τ b)))=diagonal1 (F.map τ) (F.mapIso b) := by
  exact ⟨(number_image T T' (diagonal0 τ b)).trans (SyntacticExtension.diagonal0_image T T' τ b),
    (number_image T T' (diagonal1 τ b)).trans (SyntacticExtension.diagonal1_image T T' τ b)⟩

/-- In the numerical coordinates the target pair is inseparable for every
consistent extension and every choice of source Turing morphism. -/
theorem image_pair_inseparable (hT' : Consistent T')
    (τ : nearProd (omegaObject T) (omegaObject T) ⟶ omegaObject T)
    (hτ : RecursionCategory.IsTuringMorphism τ) (b : omegaObject T ≅ coprod (omegaObject T) (omegaObject T)) :
    let p := (idempotentOrder T (number T)).symm
    let q := extensionIdempotent T T' (X:=number T)
    LocalConnectedness.Inseparable (q (p (diagonal0 τ b))) (q (p (diagonal1 τ b))) := by
  apply inseparable_of_code T' (number T')
  exact Eq.mpr (congrArg₂ (fun a b : Idem (omegaObject T') => LocalConnectedness.Inseparable a b)
    (number_image T T' (diagonal0 τ b)) (number_image T T' (diagonal1 τ b)))
    (SyntacticExtension.extension_arbitrary_pair_inseparable_v46 T T' hT' τ hτ b)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.ProgramClasses
