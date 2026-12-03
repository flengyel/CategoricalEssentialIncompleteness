/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingTuring
public import CategoricalEssentialIncompleteness.V46MillerCodingCuts
public import CategoricalEssentialIncompleteness.V46MillerCutInseparabilityRelative

/-! # Separation by one name of the sequence

The fixed-name separator in §9 distinguishes the two cuts using a single name
of the Miller sequence.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.RestrictionCategory CategoryTheory.Limits
open CategoryTheory.CoprodStruct CategoryTheory.HasCoproducts
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding
open _root_.CategoricalEssentialIncompleteness.V46.Miller.Uniform
attribute [instance 2000] Uniform.nativeRestriction

variable {P Q : Family} {query : ℕ → ℕ} (hq : Computable query)
  (hn : ∀ p ∈ Q.oracles, p ∘ query ∈ P.oracles)

def recodeFunctor : Object P ⥤ Object Q where
  obj X := ⟨X.type⟩
  map f := ⟨f.val,by
    obtain ⟨d,hd⟩ := f.represented
    obtain ⟨v,_,ve⟩ := compiler (input := id) (output := id) Computable.id hq Computable.id
    refine ⟨v d, fun p hp x y => ?_⟩
    rw [ve, Part.map_id' (f := id) (fun _ => rfl)]
    exact hd _ (hn p hp) x y⟩
  map_id _ := Arrow.ext rfl
  map_comp _ _ := Arrow.ext rfl

def recodeRange : RangeFunctor (Object P) (Object Q) where
  toFunctor := recodeFunctor hq hn
  map_restrict _ := Arrow.ext rfl
  map_range _ := Arrow.ext rfl
  map_zero _ _ := Arrow.ext rfl
  comparison_isIso X Y := by
    let F := recodeFunctor hq hn
    have h0 : F.map (i0 X Y) = i0 (F.obj X) (F.obj Y) := Arrow.ext rfl
    have h1 : F.map (i1 X Y) = i1 (F.obj X) (F.obj Y) := Arrow.ext rfl
    change IsIso (coproductComparison F X Y)
    rw [coproductComparison, h0, h1, copair_i0_i1]
    infer_instance

variable (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) (a : Point) (p : Bits)
  (hp : decodeName b p = a)

/-- Evaluation with the fixed name `p` of the point gives a functor to the
category of partial functions recursive in `p`. -/
def fixedNameFunctor : RangeFunctor (PointObject a) (RelativeObject p) :=
  recodeRange (namePermutation_computable b hb) (by
    intro u hu
    have hu' : u = p := Set.mem_singleton_iff.mp hu
    exact hu' ▸ (decodeName_canonical b p).trans hp)

private def fixedRecode :
    RangeFunctor (RelativeObject (p ∘ namePermutation b)) (RelativeObject p) :=
  recodeRange (namePermutation_computable b hb) (by
    intro u hu
    have hu' : u = p := Set.mem_singleton_iff.mp hu
    exact Set.mem_singleton_iff.mpr (congrArg (fun v => v ∘ namePermutation b) hu'))

private theorem index_first (n : ℕ) : namePermutation b (Nat.pair n 0) = b (n,0) := by
  simp [namePermutation, Nat.pairEquiv, Nat.unpair_pair]

include hb in
/-- One program in the acceptable enumeration decides whether the first digit of coordinate
`n` is zero. For every name of the point, this test separates its lower and upper cuts. -/
theorem fixed_separator {E : ℕ → Bits → ℕ → Part ℕ} (h : AcceptableEnumeration E) :
    ∃ d : ℕ, (∀ p : Bits, ∀ n, E d p n = Part.some (1-(p (b (n,0))).val)) ∧
      ∀ a : Point, ∀ p : Bits, decodeName b p = a →
        CutDigits.lowerCut a ⊆ {n | p (b (n,0)) = 0} ∧
        Disjoint {n | p (b (n,0)) = 0} (CutDigits.upperCut a) := by
  obtain ⟨t,_,te⟩ := atForeignNames h b hb
  refine ⟨t CutDigits.decisionIndex, ?_, ?_⟩
  · intro p n
    rw [te, CutDigits.decisionIndex_eval, CutDigits.decision, Function.comp_apply, index_first]
  · intro a p hp
    simpa only [CutDigits.separator, Function.comp_apply, index_first] using
      CutDigits.separates_point a _ ((decodeName_canonical b p).trans hp)

/-- The fixed-name functor sends the evaluator for the acceptable enumeration to a morphism
that fails the Turing morphism property in the category of partial functions recursive in `p`. -/
theorem mapped_evaluator_not_turing {E : ℕ → Bits → ℕ → Part ℕ} (h : AcceptableEnumeration E)
    (q : ℕ → ℚ) (onto : Function.Surjective q)
    (he : ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, Rationals.q (f n) = q n) (ha : MillerAt E b q a) :
    ¬RecursionCategory.IsTuringMorphism
      ((fixedNameFunctor b hb a p hp).toFunctor.map (evaluator h b hb a)) := by
  obtain ⟨t,ht,hc⟩ := cut_reduction h b hb q onto he
  obtain ⟨hl,hu⟩ := hc a ha
  let u := p ∘ namePermutation b
  have hu' : u ∈ representations a := (decodeName_canonical b p).trans hp
  have hsep := CutDigits.separates_point a u hu'
  let F := fixedRecode b hb p
  let g := (fixedNameFunctor b hb a p hp).toFunctor.map (evaluator h b hb a)
  have graph (e m : ℕ) : m ∈ g.val (e,e) ↔ ∀ v, decodeName b v = a → m ∈ E e v e :=
    evaluator_graph h b hb a e e m
  intro hT
  have hi := CutInseparability.turing_pair_inseparable g hT
  apply hi.no_separator
  refine ⟨F.mapIdem (CutInseparability.fixedGuard u t ht 1),
    F.mapIdem (CutInseparability.fixedGuard u t ht 0),
    F.map_complementary (CutInseparability.fixedGuard_complementary u t ht), ?_, ?_⟩
  · apply (support_le_iff _ _).mpr
    intro e hd
    obtain ⟨m,hm,hm0⟩ := (CutInseparability.support_pair0 g e).mp hd
    have hL : t e ∈ CutDigits.lowerCut a := (Set.ext_iff.mp hl e).mpr ⟨m,(graph e m).mp hm,hm0⟩
    change e ∈ support (CutInseparability.fixedGuard u t ht 1)
    rw [CutInseparability.fixedGuard_support]
    exact (CutDigits.decision_one_iff u (t e)).mpr (hsep.1 hL)
  · apply (support_le_iff _ _).mpr
    intro e hd
    obtain ⟨m,hm,hm1⟩ := (CutInseparability.support_pair1 g e).mp hd
    have hR : t e ∈ CutDigits.upperCut a := (Set.ext_iff.mp hu e).mpr ⟨m,(graph e m).mp hm,hm1⟩
    have hneq : CutDigits.decision u (t e) ≠ 1 := fun h1 =>
      Set.disjoint_left.mp hsep.2 ((CutDigits.decision_one_iff u (t e)).mp h1) hR
    change e ∈ support (CutInseparability.fixedGuard u t ht 0)
    rw [CutInseparability.fixedGuard_support]
    change CutDigits.decision u (t e) = 0
    have hbound := CutDigits.decision_le_one u (t e)
    omega

end CategoricalEssentialIncompleteness.V46.Miller.Coding
