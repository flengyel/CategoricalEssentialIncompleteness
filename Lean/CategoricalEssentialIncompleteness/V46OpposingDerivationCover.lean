/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SignedSupportSoundness

/-! # A common regular cover for opposing sentence derivations -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.FiniteSupportConsistency
variable {D : Type u} [Category.{v} D] [Regular D]

/-- Two generalized elements of one image lift over the fiber product of their covers. -/
theorem two_conclusions_on_cover {P S M : D} (c : P ⟶ S) (m n : M ⟶ S)
    (hm : (imageSubobject c).Factors m) (hn : (imageSubobject c).Factors n) :
    ∃ (W : D) (p : W ⟶ M), IsRegularEpi p ∧
      ∃ d e : W ⟶ P, d ≫ c = p ≫ m ∧ e ≫ c = p ≫ n := by
  let I := imageSubobject c
  let q := factorThruImageSubobject c
  let : IsRegularEpi q := by dsimp [q, factorThruImageSubobject]; infer_instance
  let g := I.factorThru m hm
  let h := I.factorThru n hn
  let a := pullback.snd q g
  let b := pullback.snd q h
  let x := pullback.fst a b
  let y := pullback.snd a b
  let p := x ≫ a
  have pa : p = y ≫ b := pullback.condition
  have over (t : M ⟶ S) (ht : I.Factors t) :
      pullback.fst q (I.factorThru t ht) ≫ c = pullback.snd q (I.factorThru t ht) ≫ t := by
    have w := congrArg (fun z => z ≫ I.arrow) (pullback.condition (f := q) (g := I.factorThru t ht))
    simpa only [Category.assoc, q, I, imageSubobject_arrow_comp, Subobject.factorThru_arrow] using w
  refine ⟨_,p,?_,x ≫ pullback.fst q g, y ≫ pullback.fst q h,?_,?_⟩
  · dsimp [p,x,a,b]; infer_instance
  · simpa only [p, Category.assoc] using congrArg (x ≫ ·) (over m hm)
  · rw [pa]
    simpa only [Category.assoc] using congrArg (y ≫ ·) (over n hn)

/-- The two factors are the intersection inclusion and that inclusion followed by negation. -/
theorem opposing_conclusions_on_cover {P S : D} (c : P ⟶ S) (ν : S ⟶ S) :
    let T := imageSubobject c
    let B := T ⊓ (Subobject.pullback ν).obj T
    ∃ (W : D) (p : W ⟶ (B : D)), IsRegularEpi p ∧
      ∃ d e : W ⟶ P, d ≫ c = p ≫ B.arrow ∧ e ≫ c = p ≫ B.arrow ≫ ν := by
  let T := imageSubobject c
  let B := T ⊓ (Subobject.pullback ν).obj T
  have lhs : T.Factors B.arrow := Subobject.factors_of_le _ inf_le_left (Subobject.factors_self B)
  have rhs : T.Factors (B.arrow ≫ ν) := (pullback_factors_iff ν T _).mp
    (Subobject.factors_of_le _ inf_le_right (Subobject.factors_self B))
  exact two_conclusions_on_cover c _ _ lhs rhs

variable [FinitaryExtensive D]

/-- Equal truth and falsity after an epimorphism imply that its codomain is initial. -/
def initial_of_boolean_equality_on_cover {W M : D} (p : W ⟶ M) [Epi p]
    (same : Two.constant W true = Two.constant W false) : IsInitial M := by
  have h : Two.constant M true = Two.constant M false := by
    apply (cancel_epi p).mp
    simpa only [Two.comp_constant] using same
  let z : M ⟶ ⊥_ D := (FinitaryExtensive.isPullback_initial_to_binaryCofan
    (coprodIsCoprod (⊤_ D) (⊤_ D))).lift (terminal.from M) (terminal.from M) h.symm
  exact initialIsInitial.ofStrict z

/-- If two opposing conclusions are always both true, their intersection is the bottom subobject. -/
theorem image_consistent_by_common_cover {P S : D} (c : P ⟶ S) (ν : S ⟶ S)
    (opposed : ∀ {W : D} (d e : W ⟶ P), d ≫ c ≫ ν = e ≫ c →
      Two.constant W true = Two.constant W false) :
    imageSubobject c ⊓ (Subobject.pullback ν).obj (imageSubobject c) = ⊥ := by
  let B := imageSubobject c ⊓ (Subobject.pullback ν).obj (imageSubobject c)
  obtain ⟨W,p,hp,d,e,hd,he⟩ := opposing_conclusions_on_cover c ν
  have pair : d ≫ c ≫ ν = e ≫ c := by rw [← Category.assoc, hd, he, Category.assoc]
  have initial := initial_of_boolean_equality_on_cover p (opposed d e pair)
  apply bot_unique
  rw [Subobject.bot_eq_initial_to]
  exact Subobject.le_mk_of_comm (initial.to _) (initial.hom_ext _ _)

/-- Apply the cover to the sentence derivations of the signed theory and concatenate the
actual positive support lists of the two lifted proofs. -/
theorem signed_consistent_by_common_cover {V X : D} (F : NullaryPresentations V)
    (a b : Subobject X) (L : StableListAlgebra X) (E : DecidableVariables X)
    (La : StableListAlgebra (a : D)) (Lb : StableListAlgebra (b : D))
    (initial : IsInitial (SignedSupportSoundness.parameterizedProofs F a b L)) (hd : a ⊓ b = ⊥) :
    (F.presentation X).Consistent (SignedFirstOrder.theory F a b).val := by
  let S := F.syntaxData X
  let P := F.proofs X (SignedFirstOrder.axioms F a b)
  let c := signedConclusion F a b
  apply image_consistent_by_common_cover c S.sentenceNegation
  intro W d e h
  let first := pullback.fst P.a.hom S.sentenceInclusion
  let k := SignedSupportSoundness.commonSupport F a b L La (d ≫ first) (e ≫ first)
  obtain ⟨ld,le⟩ := SignedSupportSoundness.common_truth F a b L E La Lb initial hd (d ≫ first) (e ≫ first)
  have val (s : W ⟶ pullback P.a.hom S.sentenceInclusion) :
      prod.lift k (s ≫ c) ≫ sentenceValue F L E =
        ParameterizedBooleanValuation.evaluate S L.algebra.carrier (atomAssignment L E)
          k ((s ≫ first) ≫ P.a.hom) := by
    rw [evaluate_sentence]
    congr 1
    change (s ≫ pullback.snd _ _) ≫ S.sentenceInclusion = (s ≫ pullback.fst _ _) ≫ P.a.hom
    rw [Category.assoc,Category.assoc,pullback.condition]
  have leftVal : prod.lift k (d ≫ c) ≫ sentenceValue F L E = Two.constant W true := (val d).trans ld
  have rightVal : prod.lift k (e ≫ c) ≫ sentenceValue F L E = Two.constant W true := (val e).trans le
  calc
    Two.constant W true = prod.lift k (e ≫ c) ≫ sentenceValue F L E := rightVal.symm
    _ = prod.lift k ((d ≫ c) ≫ S.sentenceNegation) ≫ sentenceValue F L E := by
      rw [Category.assoc,h]
      rfl
    _ = Two.unary Bool.not (prod.lift k (d ≫ c) ≫ sentenceValue F L E) := sentence_negation F L E _ _
    _ = Two.constant W false := by rw [leftVal,Two.unary_constant]; rfl

end CategoricalEssentialIncompleteness.V46.FiniteSupportConsistency
