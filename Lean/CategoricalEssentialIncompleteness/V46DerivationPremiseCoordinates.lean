/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46DerivationTreeMatching
public import CategoricalEssentialIncompleteness.V46ConcreteNamedComparisonRepresentation

/-! # The ordered coordinates of the premise program

The numerical tuple computed from a rule label has, at each position, the
value of the corresponding projection of its chosen categorical power. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
open CategoricalEssentialIncompleteness.V46.SyntacticLists
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.TupleCoding
open StandardInduction SyntacticSyntax SyntacticFiniteDerivations
variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]

private theorem product_cast {A B X : PredicateCategory T} (e : A=B) :
    eqToHom (congrArg (fun Y : PredicateCategory T => Y ⨯ X) e) = prod.map (eqToHom e) (𝟙 X) := by
  subst B
  simp

theorem cast_projection (X : PredicateCategory T) (n : ℕ) (k : Fin n) :
    eqToHom (finitePower_eq_polynomial T X n) ≫ powerProjection T X X n k =
      finiteChild T X n k := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    cases n with
    | zero => simp [powerProjection,finiteChild_one]
    | succ n =>
      have he : eqToHom (finitePower_eq_polynomial T X (n+2)) =
          prod.map (eqToHom (finitePower_eq_polynomial T X (n+1))) (𝟙 X) :=
        product_cast T (X := X) (finitePower_eq_polynomial T X (n+1))
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp only [he,powerProjection_last,finiteChild_last,prod.map_snd,Category.comp_id]
      · simp only [he,powerProjection_castSucc,finiteChild_castSucc,prod.map_fst_assoc,ih]

variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem representation_tuple (X Y : PredicateCategory T) (n : ℕ) (w : M)
    (p : Obj T M ((SyntaxPolynomial.power .term n).eval.obj (X,Y)))
    (h : (baseRepresentation T X Y (SyntaxPolynomial.power .term n)).val.Evalb ![w,p.val]) :
    w = tuple .square .left n (fun k => ((F T M).map (powerProjection T X Y n k) p).val) := by
  induction n generalizing w with
  | zero => exact ((baseRepresentation_unit_eval T M X Y _ _).mp h).2
  | succ n ih =>
    cases n with
    | zero =>
      change w = ((F T M).map (𝟙 X) p).val
      rw [Functor.map_id_apply]
      exact ((baseRepresentation_term_eval T M X Y _ _).mp h).2.symm
    | succ n =>
      obtain ⟨a,b,hw,ha,hb⟩ := ConcreteNamedComparison.representation_product_points T M X Y
        (SyntaxPolynomial.power .term (n+1)) .term w p h
      let left := (F T M).map (prod.fst : (SyntaxPolynomial.power .term (n+1)).eval.obj (X,Y) ⨯ X ⟶ _) p
      let right := (F T M).map (prod.snd : (SyntaxPolynomial.power .term (n+1)).eval.obj (X,Y) ⨯ X ⟶ X) p
      have hl := ih a left ha
      have hr : b = right.val := ((baseRepresentation_term_eval T M X Y _ _).mp hb).2.symm
      rw [hw,hl,hr]
      change Arithmetic.pair _ _ = Arithmetic.pair (tuple .square .left (n+1) _) _
      congr 1
      · apply congrArg (tuple .square .left (n+1))
        funext k
        simp [Fin.init,powerProjection_castSucc,left]
        rfl
      · simp [right]
        rfl

theorem finitePowerEncoder_value (X : PredicateCategory T) (n : ℕ) (p : Obj T M (finitePower X n)) :
    ((F T M).map (representedArrow T (finitePowerEncoder T X n)) p).val =
      tuple .square .left n (fun k => ((F T M).map (finiteChild T X n k) p).val) := by
  let f := finitePowerEncoder T X n
  let z := (F T M).map (representedArrow T f) p
  have hz := (PredicateInterpretation.map_class_eq_iff T M f p z).mp rfl
  obtain ⟨b,hb,hw⟩ := (finitePowerEncoder_relation T M X n p.val z.val).mp
    ((relation_class T f M p.val z.val).mpr hz)
  let g := eqToHom (C := PredicateCategory T) (finitePower_eq_polynomial T X n)
  let y : Obj T M ((SyntaxPolynomial.power .term n).eval.obj (X,X)) := ⟨b,(relation_support T g M _ _ hb).2⟩
  have hy : (F T M).map g p = y := (chosenGraph_map_iff T M g p y).mp ((chosenGraph_eval T g M _ _).mpr hb)
  change z.val = _
  rcases representation_tuple T M X X n z.val y hw with h
  rw [h]
  apply congrArg (tuple .square .left n)
  funext k
  rw [← hy,← Functor.map_comp_apply,show g ≫ powerProjection T X X n k = _ from cast_projection T X n k]

variable {F₀ : PredicateCategory T} {N : ℕ} (R : RulePresentation F₀ N)

theorem premiseIndex_value (i : Fin (N+1)) (r : Obj T M (R.instances i)) (z : Fin i.val → M) :
    (FailureOfComposition.ConcreteEvaluator.eventualGraph (premiseIndex R i)).val.Evalb
      ![r.val,tuple .exponential .right i.val z] ↔
      ∀ k,z k = ((F T M).map (R.premises i ≫ finiteChild T F₀ i.val k) r).val := by
  rw [SyntacticModel.uniform_model T M (premiseIndex_graph R i),premiseGraph_tuple]
  let f := encodedPremises T R i
  let u := (F T M).map (representedArrow T f) r
  have hu := (PredicateInterpretation.map_class_eq_iff T M f r u).mp rfl
  have he : u.val = tuple .square .left i.val (fun k => ((F T M).map
      (R.premises i ≫ finiteChild T F₀ i.val k) r).val) := by
    simp only [u,f,encodedPremises_arrow,Functor.map_comp_apply]
    exact finitePowerEncoder_value T M F₀ i.val _
  constructor
  · intro h
    have hz := (f.total_model M r.val r.property).unique h hu
    exact congrFun ((tuple_injective .square .left i.val) (hz.trans he))
  · intro h
    have hx := congrArg (tuple (M := M) .square .left i.val) (funext h)
    simpa only [← hx,he] using hu

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.TupleCoding
