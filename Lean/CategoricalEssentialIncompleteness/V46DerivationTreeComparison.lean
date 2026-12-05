/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46DerivationNodeCodes
public import CategoricalEssentialIncompleteness.V46DerivationInternalInduction

/-! # The paired trees and the postfix algebra of Lemma 6.8

Equality of two recursive codes determines the root arity, the rule label and
every ordered child code. Internal rule induction proves injectivity even for
postfix words of nonstandard length. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits
open FailureOfComposition.ProofSearch
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
open CategoricalEssentialIncompleteness.V46.SyntacticLists

namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes
open StandardInduction TupleCoding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem node_arity {m n : ℕ} {a b : M} {d : Fin m → M} {e : Fin n → M}
    (h : node m a d = node n b e) : m = n := by
  have h' := ExponentialPairing.code_injective (add_right_cancel h)
  simpa [Arithmetic.numeral_eq_natCast] using h'.1

theorem node_injective {n : ℕ} {a b : M} {d e : Fin n → M} (h : node n a d = node n b e) :
    a = b ∧ d = e := by
  have hp := (ExponentialPairing.code_injective (add_right_cancel h)).2
  have he := ExponentialPairing.code_injective hp
  exact ⟨he.1,tuple_injective .exponential .right n he.2⟩

private theorem entry_le_pack (n : ℕ) (d : Fin (n+1) → M) (j : Fin (n+1)) :
    d j ≤ pack ExponentialPairing.code .right n d := by
  induction n with
  | zero => have hj := Fin.eq_zero j; rw [hj]; rfl
  | succ n ih =>
    induction j using Fin.cases with
    | zero => exact (ExponentialPairing.code_bounds _ _).1
    | succ j => exact (ih (Fin.tail d) j).trans (ExponentialPairing.code_bounds _ _).2

theorem child_lt_node (n : ℕ) (a : M) (d : Fin n → M) (j : Fin n) :
    d j < node n a d := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    have ht : d j ≤ tuple .exponential .right (n+1) d := entry_le_pack n d j
    exact lt_of_le_of_lt ((ht.trans (ExponentialPairing.code_bounds a _).2).trans
      (ExponentialPairing.code_bounds _ _).2) (lt_add_one _)

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]
variable {F₀ : PredicateCategory T} {N : ℕ} (R : RulePresentation F₀ N)

private def uniqueness (g : Graph) (A : Type) : 𝚷₁.Semiformula A 1 :=
  let G : 𝚺₁.Semiformula A 2 := g.rew Rew.emb
  .mkPi “d. ∀ e z, !G.val d z → !G.val e z → d = e”

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem uniqueness_eval (g : Graph) (d : M) :
    (uniqueness g M).val.Eval ![d] id ↔
      ∀ e z : M, g.val.Evalb ![d,z] → g.val.Evalb ![e,z] → d = e := by
  simp [uniqueness]

section Models
variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem unique_at (d : Obj T M (derivationAlgebra T R).a.left) :
    (uniqueness (chosenGraph T (encode T R)).graph M).val.Eval ![d.val] id ↔
      ∀ e : Obj T M (derivationAlgebra T R).a.left,
        (F T M).map (encode T R) d = (F T M).map (encode T R) e → d = e := by
  rw [uniqueness_eval]
  constructor
  · intro h e he
    apply Subtype.ext
    exact h e.val _ ((chosenGraph_map_iff T M _ d _).mpr rfl)
      ((chosenGraph_map_iff T M _ e _).mpr he.symm)
  · intro h e z hd he
    let g := chosenGraph T (encode T R)
    let e' : Obj T M (derivationAlgebra T R).a.left := ⟨e,(g.support_model M e z he).1⟩
    let z' : Obj T M numbers := ⟨z,(g.support_model M e z he).2⟩
    have h₁ := (chosenGraph_map_iff T M (encode T R) d z').mp hd
    have h₂ := (chosenGraph_map_iff T M (encode T R) e' z').mp he
    exact congrArg Subtype.val (h e' (h₁.trans h₂.symm))

theorem encode_injective : Function.Injective ((F T M).map (encode T R)) := by
  intro d
  apply (unique_at T R M d).mp
  apply InternalInduction.model_rule_induction T M R
    (uniqueness (chosenGraph T (encode T R)).graph M) _ d
  intro i r ih
  apply (unique_at T R M _).mpr
  intro e he
  obtain ⟨j,s,rfl⟩ := derivation_constructor_cases T M R e
  have hn := congrArg Subtype.val he
  rw [encode_node,encode_node] at hn
  have hij : i = j := Fin.ext (node_arity hn)
  subst j
  obtain ⟨hl, hchildren⟩ := node_injective hn
  have hrs : r = s := by
    let sq := (IsPullback.of_hasPullback (R.premises i)
      (finitePowerMap (derivationAlgebra T R).a.hom i.val)).map (F T M)
    apply Types.ext_of_isPullback sq
    · exact Subtype.ext hl
    · apply SyntacticFiniteDerivations.powerPoints_ext T M _ i.val
      intro k
      have hc := congrFun hchildren k
      have hw := (unique_at T R M _).mp (ih k) _ (Subtype.ext hc)
      erw [← Functor.map_comp_apply,← Functor.map_comp_apply]
      exact hw
  rw [hrs]

end Models

def carrier : Carrier := imageCarrier (chosenGraph T (encode T R)).graph

/-- The range of the numerical fold contains exactly the recursively coded
well-typed derivations. The inverse has the converse of the fold graph. -/
def wordIso : CategoryTheory.Iso (C := PredicateCategory T)
    (derivationAlgebra T R).a.left (carrier T R) := by
  let g := chosenGraph T (encode T R)
  apply PredicateInterpretation.isoOfModelsBijective T g.corestriction
  intro M _ hM
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
  have same (d : Obj T M (derivationAlgebra T R).a.left) :
      ((F T M).map (representedArrow T g.corestriction) d).val =
        ((F T M).map (encode T R) d).val := by
    let y := (F T M).map (representedArrow T g.corestriction) d
    have hy := (PredicateInterpretation.map_class_eq_iff T M g.corestriction d y).mp rfl
    let v : Obj T M numbers := ⟨y.val,(g.support_model M d.val y.val hy).2⟩
    exact (congrArg Subtype.val ((chosenGraph_map_iff T M (encode T R) d v).mp hy)).symm
  constructor
  · intro d e he
    apply encode_injective T R M
    exact Subtype.ext ((same d).symm.trans ((congrArg Subtype.val he).trans (same e)))
  · intro y
    obtain ⟨x,hx⟩ := (imageCarrier_eval g.graph y.val).mp y.property
    let d : Obj T M (derivationAlgebra T R).a.left := ⟨x,(g.support_model M x y.val hx).1⟩
    exact ⟨d,(PredicateInterpretation.map_class_eq_iff T M g.corestriction d y).mpr hx⟩

def conclusion : @Quiver.Hom (PredicateCategory T) inferInstance (carrier T R) F₀ :=
  (wordIso T R).inv ≫ (derivationAlgebra T R).a.hom

def overIso : (derivationAlgebra T R).a ≅ Over.mk (conclusion T R) :=
  Over.isoMk (wordIso T R) (by simp [conclusion])

def treeAlgebra : Endofunctor.Algebra R.inference where
  a := Over.mk (conclusion T R)
  str := R.inference.map (overIso T R).inv ≫ (derivationAlgebra T R).str ≫ (overIso T R).hom

def algebraIso : derivationAlgebra T R ≅ treeAlgebra T R :=
  Endofunctor.Algebra.isoMk (overIso T R) (by simp [treeAlgebra, ← Functor.map_comp_assoc])

def treeInitial : IsInitial (treeAlgebra T R) := (derivationInitial T R).ofIso (algebraIso T R)

theorem fold_constructor (B : Endofunctor.Algebra R.inference) :
    (treeAlgebra T R).str ≫ ((treeInitial T R).to B).f =
      R.inference.map ((treeInitial T R).to B).f ≫ B.str :=
  ((treeInitial T R).to B).h.symm

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes
