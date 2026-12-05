/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46DerivationTupleCoding
public import CategoricalEssentialIncompleteness.V46SyntacticDerivationOriginalInputs

/-! # The premise program and the inference summand of Lemma 6.8 -/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits
open FailureOfComposition.ProofSearch FailureOfComposition.CodedObjectMembership
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates

namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.TupleCoding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def tuple (k : Pairing) (o : Association) : (n : ℕ) → (Fin n → M) → M
  | 0, _ => 0
  | n + 1, a => pack k.join o n a

theorem tuple_injective (k : Pairing) (o : Association) (n : ℕ) :
    Function.Injective (tuple (M := M) k o n) := by
  cases n with
  | zero => intro a b _; funext i; exact i.elim0
  | succ n =>
    intro a b h
    simpa only [tuple, coordinates_pack] using congrArg (coordinates k o n) h

@[simp] theorem conversion_tuple (k l : Pairing) (o p : Association) (n : ℕ)
    (a : Fin n → M) :
    (conversion k o l p n).value (tuple k o n a) = tuple l p n a := by
  cases n with
  | zero => rfl
  | succ n => exact conversion_pack k l o p n a

private theorem tupleGraph_pair (g : Graph) (n : ℕ) (a b c d : M) :
    (tupleGraph g (n+2)).val.Evalb ![Arithmetic.pair a b, Arithmetic.pair c d] ↔
      (tupleGraph g (n+1)).val.Evalb ![a,c] ∧ g.val.Evalb ![b,d] := by
  rw [tupleGraph_product]
  constructor
  · rintro ⟨a',b',c',d',hs,ht,hg,hg'⟩
    have h₁ := congrArg Arithmetic.unpair hs
    have h₂ := congrArg Arithmetic.unpair ht
    simp only [unpair_pair, Prod.mk.injEq] at h₁ h₂
    simpa only [h₁.1, h₁.2, h₂.1, h₂.2] using And.intro hg hg'
  · rintro ⟨hg,hg'⟩
    exact ⟨a,b,c,d,rfl,rfl,hg,hg'⟩

theorem tupleGraph_coordinates (g : Graph) (n : ℕ) (d z : Fin n → M) :
    (tupleGraph g n).val.Evalb ![tuple .square .left n d, tuple .square .left n z] ↔
      ∀ i, g.val.Evalb ![d i,z i] := by
  induction n with
  | zero => simp [tuple]
  | succ n ih =>
    cases n with
    | zero =>
      change g.val.Evalb ![d 0,z 0] ↔ ∀ i : Fin 1, g.val.Evalb ![d i,z i]
      exact ⟨fun h i => Fin.eq_zero i ▸ h, fun h => h 0⟩
    | succ n =>
      change (tupleGraph g (n+2)).val.Evalb
        ![Arithmetic.pair (tuple .square .left (n+1) (Fin.init d)) (d (Fin.last _)),
          Arithmetic.pair (tuple .square .left (n+1) (Fin.init z)) (z (Fin.last _))] ↔ _
      rw [tupleGraph_pair, ih]
      exact ⟨fun h i => Fin.lastCases h.2 (fun j => h.1 j) i,
        fun h => ⟨fun j => h j.castSucc,h (Fin.last _)⟩⟩

/-- Compose the premise graph of the chosen left-packed power with the conversion to
the printed right-packed exponential tuple. Its input is the original rule label. -/
def premiseGraph (p : Graph) (n : ℕ) : Graph :=
  let E := (conversion .square .left .exponential .right n).graph
  .mkSigma “r y. ∃ x, !p.val r x ∧ !E.val x y”

theorem premiseGraph_tuple (p : Graph) (n : ℕ) (r : M) (z : Fin n → M) :
    (premiseGraph p n).val.Evalb ![r,tuple .exponential .right n z] ↔
      p.val.Evalb ![r,tuple .square .left n z] := by
  have he : ∀ x : M, (conversion .square .left .exponential .right n).value x =
      tuple .exponential .right n z ↔ x = tuple .square .left n z := by
    intro x
    constructor
    · intro h
      simpa only [conversion_inverse, conversion_tuple] using
        congrArg (conversion .exponential .right .square .left n).value h
    · rintro rfl
      exact conversion_tuple _ _ _ _ _ _
  have he' (x : M) : tuple .exponential .right n z =
      (conversion .square .left .exponential .right n).value x ↔ x = tuple .square .left n z :=
    eq_comm.trans (he x)
  simp [premiseGraph, he']

private theorem tupleGraph_range (g : Graph) (n : ℕ) (x w : M)
    (hq : (tupleGraph g n).val.Evalb ![x,w]) :
    ∃ z : Fin n → M, tuple .square .left n z = w := by
  cases n with
  | zero => exact ⟨Fin.elim0, ((tupleGraph_zero _ _ _).mp hq).2.symm⟩
  | succ n => exact ⟨_,pack_coordinates .square .left n w⟩

variable {T : ArithmeticTheory} [𝗣𝗔 ⪯ T]

/-- The index of the transported premise morphism in the right-associated coordinates
of equation (8). -/
def premiseIndex {F : PredicateCategory T} {N : ℕ} (R : RulePresentation F N)
    (i : Fin (N+1)) : ℕ :=
  SyntacticSearch.searchIndex (premiseGraph (encodedPremises T R i).graph i.val)

theorem premiseIndex_graph {F : PredicateCategory T} {N : ℕ} (R : RulePresentation F N)
    (i : Fin (N+1)) :
    Uniform T
      (FailureOfComposition.ConcreteEvaluator.eventualGraph (premiseIndex R i)) (premiseGraph (encodedPremises T R i).graph i.val) := by
  apply SyntacticSearch.search_uniform_of_functional
  apply complete.{0} T
  intro M _ hM
  let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
  rw [models_iff, functionalSentence_eval]
  intro r a b ha hb
  let f := encodedPremises T R i
  let c := conversion .square .left .exponential .right i.val
  have rel (y : M) : (premiseGraph f.graph i.val).val.Evalb ![r,y] ↔
      ∃ w : M, f.graph.val.Evalb ![r,w] ∧ y = c.value w := by simp [premiseGraph,c]
  obtain ⟨v,hv,rfl⟩ := (rel a).mp ha
  obtain ⟨w,hw,rfl⟩ := (rel b).mp hb
  exact congrArg c.value ((f.total_model M r (f.support_model M r v hv).1).unique hv hw)

/-- Equation (8) at the actual literal matching pullback. -/
theorem ruleInput_coordinates {Q F : PredicateCategory T} {N : ℕ}
    (R : RulePresentation F N) (q : GraphMorphism T Q F) (i : Fin (N+1))
    (r : M) (d : Fin i.val → M) :
    (ruleInputCarrier R q i).val.Evalb ![Arithmetic.pair r (tuple .square .left i.val d)] ↔
      ∃ z : Fin i.val → M,
        (premiseGraph (encodedPremises T R i).graph i.val).val.Evalb
          ![r,tuple .exponential .right i.val z] ∧
        ∀ j, q.graph.val.Evalb ![d j,z j] := by
  rw [ruleInputCarrier, RuleInput.carrier_pair]
  change (∃ w : M, _ ∧ (tupleGraph q.graph i.val).val.Evalb ![_,w]) ↔ _
  constructor
  · rintro ⟨w,hp,hq⟩
    obtain ⟨z,rfl⟩ := tupleGraph_range q.graph i.val _ w hq
    exact ⟨z,(premiseGraph_tuple _ _ _ _).mpr hp,(tupleGraph_coordinates _ _ _ _).mp hq⟩
  · rintro ⟨z,hp,hq⟩
    exact ⟨tuple .square .left i.val z,(premiseGraph_tuple _ _ _ _).mp hp,
      (tupleGraph_coordinates _ _ _ _).mpr hq⟩

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.TupleCoding
