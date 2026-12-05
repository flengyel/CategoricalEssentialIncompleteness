/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46DerivationPremiseProgram
public import CategoricalEssentialIncompleteness.V46SyntacticFiniteDerivations

/-! # Recursive numerical constructors for Lemma 6.8

Folding postfix words into the numerical algebra retains the arity, the rule label,
and the ordered recursive codes of the children. -/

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

def numbers : Carrier := .mkSigma “x. x = x”

def node {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (n : ℕ) (r : M) (d : Fin n → M) : M :=
  ExponentialPairing.code (ORingStructure.numeral n : M) (ExponentialPairing.code r (tuple .exponential .right n d)) + 1

def pairGraph (a b : Graph) : Graph :=
  let P := ExponentialPairing.graph
  .mkSigma “x y. ∃ u v, !a.val x u ∧ !b.val x v ∧ !P.val y u v”

def arguments : (n : ℕ) → (Fin n → Graph) → Graph
  | 0, _ => .mkSigma “x y. y = 0”
  | n + 1, g => pack pairGraph .right n g

private theorem pack_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (x : M) (n : ℕ) (g : Fin (n+1) → Graph) (a : Fin (n+1) → M)
    (h : ∀ i y, (g i).val.Evalb ![x,y] ↔ y = a i) (w : M) :
    (pack pairGraph .right n g).val.Evalb ![x,w] ↔
      w = pack ExponentialPairing.code .right n a := by
  induction n generalizing w with
  | zero => exact h 0 w
  | succ n ih =>
    have ht (v : M) := ih (Fin.tail g) (Fin.tail a) (fun i => h i.succ) v
    simp [pack, pairGraph, h, ht]

def nodeGraph (n : ℕ) (label : Graph) (g : Fin n → Graph) : Graph :=
  let D := arguments n g
  let P := ExponentialPairing.graph
  .mkSigma “x y. ∃ r w a b, !label.val x r ∧ !D.val x w ∧
    !P.val a r w ∧ !P.val b !!(FiniteSigmaOne.numeralTerm n) a ∧ y = b+1”

private theorem nodeGraph_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (n : ℕ) (label : Graph) (g : Fin n → Graph) (x r : M) (d : Fin n → M)
    (hl : ∀ z, label.val.Evalb ![x,z] ↔ z = r)
    (hd : ∀ i z, (g i).val.Evalb ![x,z] ↔ z = d i) (y : M) :
    (nodeGraph n label g).val.Evalb ![x,y] ↔ y = node n r d := by
  have ha (w : M) : (arguments n g).val.Evalb ![x,w] ↔ w = tuple .exponential .right n d := by
    cases n with
    | zero => simp [arguments, tuple]
    | succ n => exact pack_eval x n g d hd w
  simp [nodeGraph, node, FiniteSigmaOne.numeralTerm, hl, ha]

variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T]
variable {F₀ : PredicateCategory T} {N : ℕ} (R : RulePresentation F₀ N)

abbrev source (i : Fin (N+1)) : PredicateCategory T :=
  R.instances i ⨯ finitePower (numbers : PredicateCategory T) i.val

def labelMap (i : Fin (N+1)) : source T R i ⟶ R.instances i := prod.fst

def childMap (i : Fin (N+1)) (k : Fin i.val) :
    source T R i ⟶ (numbers : PredicateCategory T) :=
  prod.snd ≫ finiteChild T numbers i.val k

def branchGraph (i : Fin (N+1)) : Graph :=
  nodeGraph i.val (chosenGraph T (labelMap T R i)).graph
    (fun k => (chosenGraph T (childMap T R i k)).graph)

private theorem chosen_at {A B : PredicateCategory T} (f : A ⟶ B)
    (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] (x : Obj T M A) (y : M) :
    (chosenGraph T f).graph.val.Evalb ![x.val,y] ↔ y = ((F T M).map f x).val := by
  have ht := (chosenGraph_map_iff T M f x ((F T M).map f x)).mpr rfl
  exact ⟨fun h => ((chosenGraph T f).total_model M x.val x.property).unique h ht,
    fun h => h ▸ ht⟩

private theorem branchGraph_eval (i : Fin (N+1)) (M : Type) [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : Obj T M (source T R i)) (y : M) :
    (branchGraph T R i).val.Evalb ![x.val,y] ↔
      y = node i.val ((F T M).map (labelMap T R i) x).val
        (fun k => ((F T M).map (childMap T R i k) x).val) :=
  nodeGraph_eval _ _ _ _ _ _ (chosen_at T _ M x) (fun k => chosen_at T (childMap T R i k) M x) y

def branch (i : Fin (N+1)) : GraphMorphism T (source T R i) numbers where
  graph := branchGraph T R i
  support := by
    apply complete.{0} T
    intro M _ hM
    rw [models_iff, supportSentence_eval]
    intro x y h
    have hl : ∃ r : M, (chosenGraph T (labelMap T R i)).graph.val.Evalb ![x,r] := by
      unfold branchGraph nodeGraph at h
      simp at h
      obtain ⟨r,hr,_⟩ := h
      exact ⟨r,(chosenGraph_eval T _ M x r).mpr hr⟩
    obtain ⟨r,hr⟩ := hl
    exact ⟨((chosenGraph T (labelMap T R i)).support_model M x r hr).1,by simp [numbers]⟩
  total := by
    apply complete.{0} T
    intro M _ hM
    let : M↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory (U := T) hM
    rw [models_iff, totalSentence_eval]
    intro x hx
    let z : Obj T M (source T R i) := ⟨x,hx⟩
    refine ⟨_,(branchGraph_eval T R i M z _).mpr rfl,?_⟩
    intro y hy
    exact (branchGraph_eval T R i M z y).mp hy

def algebra : Endofunctor.Algebra (PolynomialComparison.ordinary R) where
  a := numbers
  str := Sigma.desc (fun i => representedArrow T (branch T R i))

/-- Fold the original rule-labelled postfix tree into the recursive numerical codes. -/
def encode : (derivationAlgebra T R).a.left ⟶ (numbers : PredicateCategory T) :=
  treeInclusion T R ≫ ((ordinaryTreeInitial T R).to (algebra T R)).f

def inputLabel (i : Fin (N+1)) : R.ruleObject (derivationAlgebra T R).a i ⟶ R.instances i :=
  pullback.fst _ _

def recodedInput (i : Fin (N+1)) :
    R.ruleObject (derivationAlgebra T R).a i ⟶ source T R i :=
  CheckedRoot.matchingMap R (derivationAlgebra T R).a i ≫
    prod.map (𝟙 (R.instances i)) (finitePowerMap (encode T R) i.val)

theorem encode_constructor (i : Fin (N+1)) :
    derivationConstructor T R i ≫ encode T R =
      recodedInput T R i ≫ representedArrow T (branch T R i) := by
  let h := (ordinaryTreeInitial T R).to (algebra T R)
  rw [encode, ← Category.assoc, typed_constructor_tree]
  simp only [Category.assoc]
  rw [← h.h]
  simp only [PolynomialComparison.ordinary, algebra, Sigma.ι_map_assoc, Sigma.ι_comp_desc,
    recodedInput, encode, Category.assoc, prod.map_map_assoc, Category.comp_id, finitePowerMap_comp]
  rfl

private theorem recodedInput_label (i : Fin (N+1)) :
    recodedInput T R i ≫ labelMap T R i = inputLabel T R i := by
  simp [recodedInput, labelMap, inputLabel, CheckedRoot.matchingMap]

private theorem recodedInput_child (i : Fin (N+1)) (k : Fin i.val) :
    recodedInput T R i ≫ childMap T R i k = typedChild T R i k ≫ encode T R := by
  simp [recodedInput, childMap, typedChild, ruleChildren, CheckedRoot.matchingMap,
    ← Category.assoc]
  simp only [Category.assoc, finiteChild_natural]

theorem encode_node (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (i : Fin (N+1)) (r : Obj T M (R.ruleObject (derivationAlgebra T R).a i)) :
    ((F T M).map (encode T R) ((F T M).map (derivationConstructor T R i) r)).val =
      node i.val ((F T M).map (inputLabel T R i) r).val
        (fun k => ((F T M).map (encode T R) ((F T M).map (typedChild T R i k) r)).val) := by
  let x := (F T M).map (recodedInput T R i) r
  have hv := (branchGraph_eval T R i M x _).mp
    ((PredicateInterpretation.map_class_eq_iff T M (branch T R i) x _).mp rfl)
  rw [← Functor.map_comp_apply, encode_constructor, Functor.map_comp_apply]
  change ((F T M).map (representedArrow T (branch T R i)) x).val = _
  refine hv.trans ?_
  simp only [x, ← Functor.map_comp_apply, recodedInput_label, recodedInput_child]

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes
