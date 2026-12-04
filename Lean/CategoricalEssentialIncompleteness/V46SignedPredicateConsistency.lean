/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SignedDerivationInternalTruth
public import CategoricalEssentialIncompleteness.V46SignedDerivationFiniteValuation
public import CategoricalEssentialIncompleteness.V46ArithmeticSignedAtoms

/-! # Internal consistency for two disjoint arithmetic predicates

Induction on a bound for a derivation word establishes the truth of its
conclusion at every covering support. Concatenation of two supports gives
one Boolean valuation for the two judgments in every model of PA. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits
open FailureOfComposition.CodedObjectMembership
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
open CategoricalEssentialIncompleteness.V46.SyntacticLists

namespace CategoricalEssentialIncompleteness.V46.SignedPredicateConsistency
open CoveredDerivationInvariant SyntacticDerivation SyntacticSyntax ArithmeticSignedAtoms
local notation "N" => (PrintedObjectCoding.Number : PredicateCategory 𝗣𝗔)
variable (A B : Carrier)
variable {V : PredicateCategory 𝗣𝗔}
variable (S : CategoricalSyntax V (fun _ => ⊥_ (PredicateCategory 𝗣𝗔)) (fun _ => N) 0)

def axioms : Limits.coprod (C := PredicateCategory 𝗣𝗔)
    A B ⟶ S.sentenceObject :=
  coprod.desc (numberInclusion A ≫ NullaryInterpretation.atomSentence S)
    (numberInclusion B ≫ NullaryInterpretation.atomSentence S ≫ S.sentenceNegation)

def rules : RulePresentation S.algebra.a.2 2 :=
  firstOrderRules S.logicalAxioms S.sentenceInclusion (axioms A B S)
    S.quantifierConstructor S.implicationConstructor

def support : (derivationAlgebra 𝗣𝗔 (rules A B S)).a.left ⟶
    listObject 𝗣𝗔 A :=
  SignedDerivation.positiveSupport 𝗣𝗔 S.logicalAxioms S.sentenceInclusion (axioms A B S)
    S.quantifierConstructor S.implicationConstructor

variable (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local notation "P" => listObject 𝗣𝗔 N
local notation "v" => SignedFiniteFormulaValuation.valuation 𝗣𝗔 S
local notation "leaf" => SignedDerivation.positiveLeafAssignment 𝗣𝗔 S.logicalParameters
  A B

/-- The singleton fold has the canonical one-entry vector code. -/
theorem singleton_value (C : PredicateCategory 𝗣𝗔) (a : Obj 𝗣𝗔 M C) :
    ((F 𝗣𝗔 M).map (stableListAlgebra 𝗣𝗔 C).singleton a).val = adjoin a.val 0 := by
  change ((F 𝗣𝗔 M).map
    (prod.lift (𝟙 C) (terminal.from C ≫ (algebra 𝗣𝗔 C).nil) ≫ (algebra 𝗣𝗔 C).cons) a).val = _
  rw [Functor.map_comp_apply, cons_value]
  erw [ConcreteNamedComparison.model_lift_fst, ConcreteNamedComparison.model_lift_snd,
    Functor.map_id_apply, Functor.map_comp_apply, nil_value]

private theorem logical_true (l : Obj 𝗣𝗔 M P) (a : Obj 𝗣𝗔 M S.logicalParameters) :
    TrueAt 𝗣𝗔 M v l ((F 𝗣𝗔 M).map S.logicalAxioms a) := by
  obtain ⟨q, hp, ha⟩ := modelProduct_exists 𝗣𝗔 M P S.logicalParameters l a
  have h := ParameterizedBooleanModelTruth.logical_point 𝗣𝗔 M S P
    (SignedFiniteFormulaValuation.atomAssignment 𝗣𝗔 N)
    (prod.fst : P ⨯ S.logicalParameters ⟶ P) prod.snd q
  have ht := (trueAt_lift 𝗣𝗔 M v prod.fst (prod.snd ≫ S.logicalAxioms) q).mpr h
  rw [Functor.map_comp_apply, hp, ha] at ht
  exact ht

/-- All nullary labels are true on a covering alpha-support. -/
theorem leaf_truth (disjoint : ∀ x : M, ¬ (A.val.Evalb ![x] ∧ B.val.Evalb ![x])) (l : Obj 𝗣𝗔 M P)
    (hl : (FiniteSigmaOne.allEntriesCondition A).Evalb ![l.val])
    (a : Obj 𝗣𝗔 M ((rules A B S).instances 0))
    (hc : ArithmeticFiniteCoverage.Covers ((F 𝗣𝗔 M).map leaf a).val l.val) :
    TrueAt 𝗣𝗔 M v l ((F 𝗣𝗔 M).map ((rules A B S).conclusion 0) a) := by
  rcases modelSum_cases 𝗣𝗔 M S.logicalParameters
    (Limits.coprod (C := PredicateCategory 𝗣𝗔)
      A B) a with ⟨x, hx⟩ | ⟨ab, hab⟩
  · rw [← hx]
    have he : (coprod.inl : S.logicalParameters ⟶ (rules A B S).instances 0) ≫
        (rules A B S).conclusion 0 = S.logicalAxioms := by
      simp [rules, firstOrderRules]
    have h := ConcreteNamedComparison.parameterPoint_diagram 𝗣𝗔 M coprod.inl
      ((rules A B S).conclusion 0) (𝟙 _) S.logicalAxioms
      (by simpa only [Category.id_comp] using he) x
    simp only [Functor.map_id_apply] at h
    exact h.symm ▸ logical_true S M l x
  · rcases modelSum_cases 𝗣𝗔 M A B ab with
      ⟨x, hx⟩ | ⟨x, hx⟩
    · let j : @Quiver.Hom (PredicateCategory 𝗣𝗔) inferInstance
        A ((rules A B S).instances 0) := coprod.inl ≫ coprod.inr
      have hj : (F 𝗣𝗔 M).map j x = a := by
        dsimp only [j]
        erw [Functor.map_comp_apply, hx, hab]
      have hs : j ≫ leaf = (stableListAlgebra 𝗣𝗔 A).singleton := by
        simp [j, SignedDerivation.positiveLeafAssignment]
      have hs' := ConcreteNamedComparison.parameterPoint_diagram 𝗣𝗔 M j leaf (𝟙 _)
        (stableListAlgebra 𝗣𝗔 A).singleton
        (by simpa only [Category.id_comp] using hs) x
      simp only [Functor.map_id_apply, hj] at hs'
      have hm : MemVec x.val l.val := by
        have hcov := hc
        erw [hs'] at hcov
        erw [singleton_value, ArithmeticFiniteCoverage.covers_adjoin] at hcov
        exact hcov.1
      have he : j ≫ (rules A B S).conclusion 0 =
          numberInclusion A ≫ NullaryInterpretation.atomFormula S := by
        simp [j, rules, firstOrderRules, axioms, Category.assoc]
      have he' := ConcreteNamedComparison.parameterPoint_diagram 𝗣𝗔 M j ((rules A B S).conclusion 0)
        (𝟙 _) (numberInclusion A ≫ NullaryInterpretation.atomFormula S)
        (by simpa only [Category.id_comp] using he) x
      simp only [Functor.map_id_apply, hj] at he'
      exact he'.symm ▸ positive_of_member M S l x hm
    · let j : @Quiver.Hom (PredicateCategory 𝗣𝗔) inferInstance
        B ((rules A B S).instances 0) := coprod.inr ≫ coprod.inr
      have hj : (F 𝗣𝗔 M).map j x = a := by
        dsimp only [j]
        erw [Functor.map_comp_apply, hx, hab]
      have he : j ≫ (rules A B S).conclusion 0 =
          numberInclusion B ≫ NullaryInterpretation.atomFormula S ≫
            S.negationConstructor := by
        simp [j, rules, firstOrderRules, axioms, Category.assoc,
          CategoricalSyntax.sentenceNegation_inclusion]
      have he' := ConcreteNamedComparison.parameterPoint_diagram 𝗣𝗔 M j ((rules A B S).conclusion 0)
        (𝟙 _) (numberInclusion B ≫ NullaryInterpretation.atomFormula S ≫
          S.negationConstructor) (by simpa only [Category.id_comp] using he) x
      simp only [Functor.map_id_apply, hj] at he'
      exact he'.symm ▸ negative_of_absence M S l x (fun hm => disjoint x.val
        ⟨(ArithmeticSignedFiniteSupport.all_entries_iff A l.val).mp hl _ hm,x.property⟩)

/-- Every internal derivation of the diagonal signed calculus is true on
any alpha-support covering its positive leaves. -/
theorem internal_truth (disjoint : ∀ x : M, ¬ (A.val.Evalb ![x] ∧ B.val.Evalb ![x])) (l : Obj 𝗣𝗔 M P)
    (hl : (FiniteSigmaOne.allEntriesCondition A).Evalb ![l.val])
    (q : Obj 𝗣𝗔 M (derivationAlgebra 𝗣𝗔 (rules A B S)).a.left)
    (hc : ArithmeticFiniteCoverage.Covers ((F 𝗣𝗔 M).map (support A B S) q).val l.val) :
    TrueAt 𝗣𝗔 M v l ((F 𝗣𝗔 M).map (derivationAlgebra 𝗣𝗔 (rules A B S)).a.hom q) := by
  exact SignedDerivation.truth_from_leaves 𝗣𝗔 M S (axioms A B S) P
    (SignedFiniteFormulaValuation.atomAssignment 𝗣𝗔 N) l (leaf_truth A B S M disjoint l hl) q hc

local notation "Q" => derivationAlgebra 𝗣𝗔 (rules A B S)

/-- The same concatenated support serves both derivations, including
when their internal codes and support lengths are nonstandard. -/
def jointSupport (p q : Obj 𝗣𝗔 M (Q).a.left) : Obj 𝗣𝗔 M P :=
  ⟨SyntacticSyntax.Words.append ((F 𝗣𝗔 M).map (support A B S) p).val
    ((F 𝗣𝗔 M).map (support A B S) q).val,
    (listCarrier_eval N _).mpr (by intro i hi; exact memberFormula_omega_eval _)⟩

theorem jointSupport_positive (p q : Obj 𝗣𝗔 M (Q).a.left) :
    (FiniteSigmaOne.allEntriesCondition A).Evalb
      ![(jointSupport A B S M p q).val] := by
  apply (ArithmeticSignedFiniteSupport.all_entries_append _ _ _).mpr
  exact ⟨SignedDerivation.canonical_support 𝗣𝗔 S.logicalAxioms S.sentenceInclusion (axioms A B S)
      S.quantifierConstructor S.implicationConstructor p,
    SignedDerivation.canonical_support 𝗣𝗔 S.logicalAxioms S.sentenceInclusion (axioms A B S)
      S.quantifierConstructor S.implicationConstructor q⟩

theorem joint_left_truth (disjoint : ∀ x : M, ¬ (A.val.Evalb ![x] ∧ B.val.Evalb ![x])) (p q : Obj 𝗣𝗔 M (Q).a.left) :
    TrueAt 𝗣𝗔 M v (jointSupport A B S M p q) ((F 𝗣𝗔 M).map (Q).a.hom p) :=
  internal_truth A B S M disjoint _ (jointSupport_positive A B S M p q) p
    (ArithmeticFiniteCoverage.covers_append_left _ _)

theorem joint_right_truth (disjoint : ∀ x : M, ¬ (A.val.Evalb ![x] ∧ B.val.Evalb ![x])) (p q : Obj 𝗣𝗔 M (Q).a.left) :
    TrueAt 𝗣𝗔 M v (jointSupport A B S M p q) ((F 𝗣𝗔 M).map (Q).a.hom q) :=
  internal_truth A B S M disjoint _ (jointSupport_positive A B S M p q) q
    (ArithmeticFiniteCoverage.covers_append_right _ _)

/-- A formula and its negation cannot both be true at the same support. -/
theorem trueAt_not_negation (l : Obj 𝗣𝗔 M P) (f : Obj 𝗣𝗔 M S.algebra.a.2)
    (hf : TrueAt 𝗣𝗔 M v l f)
    (hn : TrueAt 𝗣𝗔 M v l ((F 𝗣𝗔 M).map S.negationConstructor f)) : False := by
  obtain ⟨w, hp, hw⟩ := modelProduct_exists 𝗣𝗔 M P S.algebra.a.2 l f
  have hf' := hf w hp hw
  have hn' : (F 𝗣𝗔 M).map
      (ParameterizedBooleanValuation.evaluate S P (SignedFiniteFormulaValuation.atomAssignment 𝗣𝗔 N)
        prod.fst (prod.snd ≫ S.negationConstructor)) w =
      (F 𝗣𝗔 M).map (Two.constant _ true) w := by
    apply (trueAt_lift 𝗣𝗔 M v prod.fst (prod.snd ≫ S.negationConstructor) w).mp
    rw [Functor.map_comp_apply, hp, hw]
    exact hn
  rw [ParameterizedBooleanValuation.evaluate_negation] at hn'
  have hv : ParameterizedBooleanValuation.evaluate S P
      (SignedFiniteFormulaValuation.atomAssignment 𝗣𝗔 N) prod.fst prod.snd = v := by
    rw [ParameterizedBooleanValuation.evaluate, prod.lift_fst_snd, Category.id_comp]
    rfl
  rw [hv] at hn'
  have hfalse := ConcreteNamedComparison.model_unary 𝗣𝗔 M Bool.not v w true hf'
  have he : (F 𝗣𝗔 M).map (Two.constant (P ⨯ S.algebra.a.2) false) w =
      (F 𝗣𝗔 M).map (Two.constant (P ⨯ S.algebra.a.2) true) w := hfalse.symm.trans hn'
  change (F 𝗣𝗔 M).map (terminal.from _ ≫ coprod.inl) w =
    (F 𝗣𝗔 M).map (terminal.from _ ≫ coprod.inr) w at he
  rw [Functor.map_comp_apply, Functor.map_comp_apply] at he
  exact modelSum_disjoint 𝗣𝗔 M (⊤_ (PredicateCategory 𝗣𝗔)) (⊤_ (PredicateCategory 𝗣𝗔)) _ _ he

/-- In every model of Peano arithmetic, no two internal derivations conclude
a formula and its negation. -/
theorem no_contradictory_derivations (disjoint : ∀ x : M, ¬ (A.val.Evalb ![x] ∧ B.val.Evalb ![x])) (p q : Obj 𝗣𝗔 M (Q).a.left)
    (h : (F 𝗣𝗔 M).map (Q).a.hom q =
      (F 𝗣𝗔 M).map S.negationConstructor ((F 𝗣𝗔 M).map (Q).a.hom p)) : False := by
  have hq := joint_right_truth A B S M disjoint p q
  rw [h] at hq
  exact trueAt_not_negation S M _ _ (joint_left_truth A B S M disjoint p q) hq

/-- The carrier and graphs are those of the signed proof algebra. -/
def consistencySentence : ArithmeticSentence :=
  let D := (Q).a.left
  let C := (chosenGraph 𝗣𝗔 (Q).a.hom).graph
  let G := (chosenGraph 𝗣𝗔 S.negationConstructor).graph
  “∀ p q f n, !D.val p → !D.val q → !C.val p f → !C.val q n → !G.val f n → ⊥”

@[simp] theorem consistencySentence_eval
    {M : Type} [ORingStructure M] :
    (consistencySentence A B S).Evalb (M := M) ![] ↔
      ∀ p q f n : M,
        (Q).a.left.val.Evalb ![p] → (Q).a.left.val.Evalb ![q] →
        (chosenGraph 𝗣𝗔 (Q).a.hom).graph.val.Evalb ![p, f] →
        (chosenGraph 𝗣𝗔 (Q).a.hom).graph.val.Evalb ![q, n] →
        (chosenGraph 𝗣𝗔 S.negationConstructor).graph.val.Evalb ![f, n] → False := by
  simp [consistencySentence]

/-- PA proves consistency for all internal codes of the signed calculus. -/
theorem consistency_PA (hd : 𝗣𝗔 ⊢ SignedDerivation.disjointnessSentence A B) : 𝗣𝗔 ⊢ consistencySentence A B S := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff, consistencySentence_eval]
  intro p q f n hp hq hf hn hg
  let pp : Obj 𝗣𝗔 M (Q).a.left := ⟨p, hp⟩
  let qq : Obj 𝗣𝗔 M (Q).a.left := ⟨q, hq⟩
  let ff : Obj 𝗣𝗔 M S.algebra.a.2 :=
    ⟨f, ((chosenGraph 𝗣𝗔 (Q).a.hom).support_model M p f hf).2⟩
  let nn : Obj 𝗣𝗔 M S.algebra.a.2 :=
    ⟨n, ((chosenGraph 𝗣𝗔 (Q).a.hom).support_model M q n hn).2⟩
  have hpf : (F 𝗣𝗔 M).map (Q).a.hom pp = ff :=
    (chosenGraph_map_iff 𝗣𝗔 M (Q).a.hom pp ff).mp hf
  have hqn : (F 𝗣𝗔 M).map (Q).a.hom qq = nn :=
    (chosenGraph_map_iff 𝗣𝗔 M (Q).a.hom qq nn).mp hn
  have hfn : (F 𝗣𝗔 M).map S.negationConstructor ff = nn :=
    (chosenGraph_map_iff 𝗣𝗔 M S.negationConstructor ff nn).mp hg
  have disjoint : ∀ x : M, ¬ (A.val.Evalb ![x] ∧ B.val.Evalb ![x]) := by
    simpa only [models_iff, SignedDerivation.disjointnessSentence, Semiformula.eval_all,
      LogicalConnective.HomClass.map_neg, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.neg_eq, LogicalConnective.Prop.and_eq] using
      consequence_iff.mp (Theory.Proof.sound hd) M inferInstance
  apply no_contradictory_derivations A B S M disjoint pp qq
  exact hqn.trans (hfn.symm.trans (congrArg ((F 𝗣𝗔 M).map S.negationConstructor) hpf.symm))

end CategoricalEssentialIncompleteness.V46.SignedPredicateConsistency
