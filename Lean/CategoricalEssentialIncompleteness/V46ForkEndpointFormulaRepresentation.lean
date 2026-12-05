/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ForkEndpointFormulas
public import CategoricalEssentialIncompleteness.V46ForkEndpointElements
public import CategoricalEssentialIncompleteness.V46ForkFirstOrderErasure

/-! # Formula representation at each fork component

The constructors of the nullary syntax in Proposition 10.8 identify its formula points
at a component with finite trees labeled by the atoms there.
-/

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.EndpointCoverage
open EndpointSyntax
universe v u
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {W V X : D}
variable (S : CategoricalSyntax V (fun _ => ⊥_ D) (fun _ => X) 0)
abbrev Name (W V : D) := ℕ ≃ (W ⟶ V)
abbrev Connected (W : D) := ∀ (A B : D),
  Function.Bijective (Sum.elim (fun (f : W ⟶ A) => f ≫ (coprod.inl : A ⟶ A ⨿ B))
    (fun (f : W ⟶ B) => f ≫ coprod.inr))
abbrev Shape (A F : Type*) := (((((ℕ × ℕ) ⊕ A) ⊕ F) ⊕ (F × F)) ⊕ (ℕ × F))

def post {A B : D} (e : A ≅ B) : (W ⟶ A) ≃ (W ⟶ B) where
  toFun f := f ≫ e.hom
  invFun f := f ≫ e.inv
  left_inv f := by simp
  right_inv f := by simp

def pair (A B : D) : ((W ⟶ A) × (W ⟶ B)) ≃ (W ⟶ A ⨯ B) where
  toFun f := prod.lift f.1 f.2
  invFun f := (f ≫ prod.fst, f ≫ prod.snd)
  left_inv f := by simp
  right_inv f := by simp

def plus (h : Connected W) (A B : D) := Equiv.ofBijective _ (h A B)

def plusEquiv (h : Connected W) {A B : D} {L R : Type*}
    (a : L ≃ (W ⟶ A)) (b : R ≃ (W ⟶ B)) :=
  (Equiv.sumCongr a b).trans (plus h A B)

def pairEquiv {A B : D} {L R : Type*}
    (a : L ≃ (W ⟶ A)) (b : R ≃ (W ⟶ B)) :=
  (Equiv.prodCongr a b).trans (pair A B)

def layerEquiv (h : Connected W) (n : Name W V) :
    Shape (W ⟶ X) (W ⟶ S.algebra.a.2) ≃ (W ⟶ S.algebra.a.2) := by
  let term : ℕ ≃ (W ⟶ S.algebra.a.1) := n.trans (post (NullaryInterpretation.variableIso S))
  let atom : (W ⟶ X) ≃ (W ⟶ X ⨯ (⊤_ D)) := post (NullaryInterpretation.terminalProductIso X)
  let same := Equiv.refl (W ⟶ S.algebra.a.2)
  haveI : IsIso S.algebra.str := Endofunctor.Algebra.Initial.str_isIso S.initial
  haveI : IsIso S.algebra.str.2 := by
    change IsIso ((CategoryTheory.Prod.snd D D).map S.algebra.str)
    infer_instance
  exact (plusEquiv h (plusEquiv h (plusEquiv h (plusEquiv h (pairEquiv term term) atom) same)
    (pairEquiv same same)) (pairEquiv n same)).trans (post (asIso S.algebra.str.2))

def roll (n : ℕ → (W ⟶ V)) :
    Shape (W ⟶ X) (W ⟶ S.algebra.a.2) → (W ⟶ S.algebra.a.2)
  | .inl (.inl (.inl (.inl (x, y)))) => prod.lift (Tm S n x) (Tm S n y) ≫ S.equalityConstructor
  | .inl (.inl (.inl (.inr a))) => a ≫ NullaryInterpretation.atomFormula S
  | .inl (.inl (.inr p)) => p ≫ S.negationConstructor
  | .inl (.inr (p, q)) => prod.lift p q ≫ S.implicationConstructor
  | .inr (x, p) => prod.lift (n x) p ≫ S.quantifierConstructor

theorem roll_bij (h : Connected W) (n : Name W V) : Function.Bijective (roll S n) := by
  have hfun : (layerEquiv S h n).toFun = roll S n := by
    funext s
    rcases s with (((⟨x,y⟩|a)|p)|⟨p,q⟩)|⟨x,p⟩ <;>
      simp [layerEquiv,roll,post,pair,plus,plusEquiv,pairEquiv,Tm,
        CategoricalSyntax.equalityConstructor, CategoricalSyntax.relationConstructors,
        CategoricalSyntax.negationConstructor, CategoricalSyntax.negationInjection,
        CategoricalSyntax.implicationConstructor, CategoricalSyntax.quantifierConstructor,
        NullaryInterpretation.atomFormula,NullaryInterpretation.terminalProductIso,
        NullaryInterpretation.variableIso, prod.comp_lift_assoc, Category.assoc] <;> rfl
  rw [← hfun]
  exact (layerEquiv S h n).bijective

variable (n : ℕ → (W ⟶ V))

def outer : Tree (W ⟶ X) → Shape (W ⟶ X) (W ⟶ S.algebra.a.2)
  | .equal x y => .inl (.inl (.inl (.inl (x,y))))
  | .atom a => .inl (.inl (.inl (.inr a)))
  | .neg p => .inl (.inl (.inr (encode S n p)))
  | .imp p q => .inl (.inr (encode S n p, encode S n q))
  | .all x p => .inr (x,encode S n p)

theorem encode_outer (t : Tree (W ⟶ X)) : encode S n t = roll S n (outer S n t) := by
  cases t <;> rfl

theorem injective (h : Connected W) (n : Name W V) : Function.Injective (encode S n) := by
  intro a
  induction a with
  | _ =>
    intro b eq
    rw [encode_outer, encode_outer S n b] at eq
    have he := (roll_bij S h n).1 eq
    cases b <;> simp only [outer, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      Tree.equal.injEq, Tree.atom.injEq, Tree.neg.injEq,
        Tree.imp.injEq, Tree.all.injEq, reduceCtorEq] at he ⊢
    all_goals first | contradiction | tauto

theorem surjective (h : Connected W) (n : Name W V) (rank : (W ⟶ S.algebra.a.2) → ℕ)
    (hn : ∀ p, rank p < rank (p ≫ S.negationConstructor))
    (hi : ∀ p q, max (rank p) (rank q) < rank (prod.lift p q ≫ S.implicationConstructor))
    (hq : ∀ x p, rank p < rank (prod.lift (n x) p ≫ S.quantifierConstructor)) :
    Function.Surjective (encode S n) := by
  intro f
  induction f using (measure rank).wf.induction with
  | h f ih =>
    obtain ⟨s, rfl⟩ := (roll_bij S h n).2 f
    rcases s with (((⟨x,y⟩|a)|p)|⟨p,q⟩)|⟨x,p⟩
    · exact ⟨.equal x y,rfl⟩
    · exact ⟨.atom a,rfl⟩
    · obtain ⟨t,rfl⟩ := ih p (hn p)
      exact ⟨.neg t,rfl⟩
    · obtain ⟨t,rfl⟩ := ih p (lt_of_le_of_lt (le_max_left _ _) (hi p q))
      obtain ⟨u,rfl⟩ := ih q (lt_of_le_of_lt (le_max_right _ _) (hi _ q))
      exact ⟨.imp t u,rfl⟩
    · obtain ⟨t,rfl⟩ := ih p (hq x p)
      exact ⟨.all x t,rfl⟩

section Component
open CategoricalEssentialIncompleteness.LocalConnectedness
open ForkDerivation.Diagram ForkFirstOrderErasure EndpointElements
local notation "N" => ForkFirstOrderFormula.numbers
local notation "F" => ForkFirstOrderErasure.formulas

def rankAdd {Y : Object} (a b : Y ⟶ N) : Y ⟶ N where
  app j := ForkDerivation.Component.scalarCombine (a.app j) (b.app j)
    (fun z => z.1 + z.2 + 1)
    ((Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)
      (Primrec.const 1)).to_comp)
  naturality {j k} u := by
    apply NumericalTuples.Map.ext
    funext x
    apply Subtype.ext
    have ha := congrArg (fun (f : Y.obj j ⟶ (N).obj k) => (f.toFun x).val) (a.naturality u)
    have hb := congrArg (fun (f : Y.obj j ⟶ (N).obj k) => (f.toFun x).val) (b.naturality u)
    change ((a.app k).toFun ((Y.map u).toFun x)).val = ((a.app j).toFun x).val at ha
    change ((b.app k).toFun ((Y.map u).toFun x)).val = ((b.app j).toFun x).val at hb
    change _ + _ + 1 = _ + _ + 1
    rw [ha,hb]

def rankZero (Y : Object) : Y ⟶ N where
  app j := NumericalTuples.terminalMap (Y.obj j) ≫
    NumericalUnderlying.point ⟨(0 : ℕ), Set.mem_univ _⟩
  naturality {_ _} _ := NumericalTuples.Map.ext rfl

def rankAlgebra : NullarySyntaxAlgebra.Algebra (N) labels where
  a := (⊤_ Object, N)
  str := (coprod.desc (terminal.from _) (terminal.from _),
    coprod.desc (coprod.desc (coprod.desc (coprod.desc (rankZero _) (rankZero _))
      (rankAdd (𝟙 _) (𝟙 _))) (rankAdd prod.fst prod.snd)) (rankAdd prod.snd prod.snd))

def rankHom := firstOrder.initial.to rankAlgebra
def sizeMap : F ⟶ N := rankHom.f.2

theorem size_neg : firstOrder.negationConstructor ≫ sizeMap = sizeMap ≫ rankAdd (𝟙 _) (𝟙 _) := by
  exact (NullarySyntaxAlgebra.hom_negation rankHom).trans (congrArg (sizeMap ≫ ·) (by
    change coprod.inr ≫ coprod.inl ≫ coprod.inl ≫ coprod.desc _ _ = _
    erw [coprod.inl_desc, coprod.inl_desc, coprod.inr_desc]
    rfl))

theorem size_imp : firstOrder.implicationConstructor ≫ sizeMap =
    prod.map sizeMap sizeMap ≫ rankAdd prod.fst prod.snd := by
  exact (NullarySyntaxAlgebra.hom_implication rankHom).trans
    (congrArg (prod.map sizeMap sizeMap ≫ ·) (by
    change coprod.inr ≫ coprod.inl ≫ coprod.desc _ _ = _
    erw [coprod.inl_desc, coprod.inr_desc]
    rfl))

theorem size_all : firstOrder.quantifierConstructor ≫ sizeMap =
    prod.map (𝟙 _) sizeMap ≫ rankAdd prod.snd prod.snd := by
  exact (NullarySyntaxAlgebra.hom_quantifier rankHom).trans
    (congrArg (prod.map (𝟙 (N)) sizeMap ≫ ·) (by
    change coprod.inr ≫ coprod.desc _ _ = _
    erw [coprod.inr_desc]
    rfl))

def observe (j : WalkingSpan) (f : EndpointElements.W j ⟶ N) : ℕ := (points j (N) f).val
def rank (j : WalkingSpan) (f : EndpointElements.W j ⟶ F) : ℕ := observe j (f ≫ sizeMap)

theorem observe_add (j : WalkingSpan) {Y : Object} (u : EndpointElements.W j ⟶ Y) (a b : Y ⟶ N) :
    observe j (u ≫ rankAdd a b) = observe j (u ≫ a) + observe j (u ≫ b) + 1 := by
  simp only [observe,points_comp]
  rfl

theorem bijective (j : WalkingSpan) : Function.Bijective (encode firstOrder (name j)) := by
  let h := coprod_bijective j
  let n := (numEquiv j).symm
  refine ⟨injective firstOrder h n, surjective firstOrder h n (rank j) ?_ ?_ ?_⟩
  · intro p
    unfold rank
    rw [Category.assoc, size_neg, ← Category.assoc, observe_add, Category.comp_id]
    omega
  · intro p q
    simp only [rank,Category.assoc, size_imp, prod.lift_map_assoc, observe_add,
      prod.lift_fst, prod.lift_snd]
    omega
  · intro x p
    simp only [rank,Category.assoc, size_all,prod.lift_map_assoc, observe_add,
      prod.lift_snd]
    omega

end Component
end CategoricalEssentialIncompleteness.V46.EndpointCoverage
