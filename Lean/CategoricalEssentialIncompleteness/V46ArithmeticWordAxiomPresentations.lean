/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticWordAxiomFibers
public import CategoricalEssentialIncompleteness.V46IndexedAxiomPresentations

/-! # The axiom presentations of Section 8.2 in the arithmetic word numbering

The domains of the chosen evaluator are the computably enumerable subsets of
the natural numbers. Two numeral fibers can agree on every standard word even
though PA cannot prove their axiom predicates equivalent. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch FailureOfComposition.ConcreteEvaluator

namespace CategoricalEssentialIncompleteness.V46.ArithmeticWordAxiomPresentations
open NamedArithmeticSignature SyntacticPredicates SyntaxLabelRecords
open KleeneEquational KleeneEquational.PrimeCoordinates
open ArithmeticWordSelector ArithmeticWordAxiomFibers
local notation "H" => UniformTrace.graph
local notation "N" => ArithmeticIndexedAxioms.sentencePredicate
local notation "S" => ArithmeticWordSentences.predicate

variable (G : 𝚺₁.Semisentence 3) (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G)

private theorem history_standard (i x y : ℕ) :
    (H).val.Evalb ![i,x,y] ↔ y ∈ Kleene.eval i x := by
  have h := canonicalPartrecGraphFormula_eval_iff_eventualGraph (M := ℕ) i x y
  simp only [numeral_eq_natCast_app, natCast_nat] at h
  exact h.trans (eventualGraph_adequate i x y)

include agree in
theorem enumerable_iff_domain (W : Set ℕ) :
    REPred (· ∈ W) ↔ ∃ e : ℕ, ∀ x : ℕ, x ∈ W ↔ ∃ y : ℕ, G.val.Evalb ![e,x,y] := by
  constructor
  · intro h
    obtain ⟨f,hf,dom⟩ := REPred.iff'.mp h
    let g (x : ℕ) := (f x).map fun _ => (0 : ℕ)
    have hg : Partrec g := Partrec.map hf (Computable.const 0).to₂
    let i := Kleene.indexOf g hg
    refine ⟨EquationalParameters.reverseIndex i, fun x => ?_⟩
    have hd : x ∈ W ↔ (Kleene.eval i x).Dom := by
      simpa [i,Kleene.eval_indexOf,g] using dom x
    rw [hd,Part.dom_iff_mem]
    exact exists_congr fun y => (history_standard i x y).symm.trans
      ((EquationalParameters.reverse_at i x y).symm.trans (ChosenTrace.agreement_at G agree _ x y).symm)
  · rintro ⟨e,he⟩
    let i := historyIndex computationGraph e
    have hi : Partrec (Kleene.eval i) :=
      Nat.Partrec.Code.eval_part.comp (Computable.const (Denumerable.ofNat Nat.Partrec.Code i)) Computable.id
    apply hi.dom_re.of_eq
    intro x
    rw [he x,Part.dom_iff_mem]
    exact exists_congr fun y => (history_standard i x y).symm.trans
      ((EquationalParameters.forward_at e x y).trans (ChosenTrace.agreement_at G agree e x y).symm)

include agree in
/-- A set of additional sentence axioms has an index in the sense of
Pour-El's Definition 8 exactly when its set of printed codes is c.e. -/
theorem enumerable_sentence_axioms (W : Set PourElPresentation.Sentence) :
    REPred (fun z : ℕ => ∃ s ∈ W, ArithmeticWordCodes.word s.val = z) ↔
      ∃ e : ℕ, EffectiveExtension.Enumerates G W e := by
  let codes : Set ℕ := {z | ∃ s ∈ W, ArithmeticWordCodes.word s.val = z}
  apply (enumerable_iff_domain G agree codes).trans
  exact exists_congr fun e =>
    ⟨fun h z => (h z).symm, fun h z => (h z).symm⟩

def readingGraph (i : ℕ) : Graph :=
  let R := toWordGraph bound
  .mkSigma “z y. ∃ w, !R.val w z ∧ !(H).val !!(i) w y”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

@[simp] theorem readingGraph_eval (i : ℕ) (z y : M) :
    (readingGraph i).val.Evalb ![z,y] ↔ (H).val.Evalb ![(i : M),toPolynomialWord bound z,y] := by
  simp [readingGraph,numeral_eq_natCast_app]

end Models

theorem readingGraph_functional (i : ℕ) : 𝗣𝗔 ⊢ functionalSentence (readingGraph i) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro x y z hy hz
  exact UniformTrace.output_unique (i : M) (toPolynomialWord bound x) y z
    ((readingGraph_eval i x y).mp hy) ((readingGraph_eval i x z).mp hz)

def index (i : ℕ) : ℕ := EquationalParameters.program (readingGraph i)

include agree in
theorem index_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (i : ℕ) (z y : M) :
    G.val.Evalb ![(index i : M),z,y] ↔ (H).val.Evalb ![(i : M),toPolynomialWord bound z,y] :=
  (ChosenTrace.agreement_at G agree (index i : M) z y).trans
    ((EquationalParameters.program_eval _ (readingGraph_functional i) z y).trans (readingGraph_eval i z y))

include agree in
theorem fiber_reading {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (i : ℕ) (z : M) :
    (fiber G (index i)).val.Evalb ![z] ↔ (S).val.Evalb ![z] ∧
      (IndexedAxiomPresentations.axiomPredicate i).val.Evalb ![toPolynomialWord bound z] := by
  rw [fiber_eval, wordAxioms_eval]
  apply and_congr_right
  intro hz
  obtain ⟨w, hw, hz'⟩ := (ArithmeticWordSentences.predicate_eval z).mp hz
  have hs : (N).val.Evalb ![toPolynomialWord bound z] := by
    rw [hz', ArithmeticWordSentences.read_written w hw]
    exact hw
  refine (or_congr Iff.rfl (exists_congr fun y => index_eval G agree i z y)).trans ?_
  exact (and_iff_right hs).symm.trans
    (ArithmeticIndexedAxioms.fiberAxioms_eval M ArithmeticIndexedPAEnumeration.axiomCodes
      i (toPolynomialWord bound z)).symm

def equivalenceSentence (e d : ℕ) : ArithmeticSentence :=
  let A := fiber G e
  let B := fiber G d
  “∀ z, !A.val z ↔ !B.val z”

private theorem equivalence_models {M : Type} [ORingStructure M] (e d : ℕ) :
    M↓[ℒₒᵣ] ⊧ equivalenceSentence G e d ↔
      ∀ z : M, (fiber G e).val.Evalb ![z] ↔ (fiber G d).val.Evalb ![z] := by
  simp [models_iff,equivalenceSentence]

include agree in
private theorem fiber_written {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (i : ℕ) (w : M) (hw : (N).val.Evalb ![w]) :
    (fiber G (index i)).val.Evalb ![fromPolynomialWord bound w] ↔
      (IndexedAxiomPresentations.axiomPredicate i).val.Evalb ![w] := by
  have written := (ArithmeticWordSentences.predicate_eval _).mpr ⟨w, hw, rfl⟩
  rw [fiber_reading G agree, and_iff_right written, ArithmeticWordSentences.read_written w hw]

private theorem axiom_requires_sentence {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (i : ℕ) (w : M) (h : (IndexedAxiomPresentations.axiomPredicate i).val.Evalb ![w]) :
    (N).val.Evalb ![w] :=
  ((ArithmeticIndexedAxioms.fiberAxioms_eval M ArithmeticIndexedPAEnumeration.axiomCodes i w).mp h).1

include agree in
private theorem reflect_equivalence (i j : ℕ)
    (hp : 𝗣𝗔 ⊢ equivalenceSentence G (index i) (index j)) :
    𝗣𝗔 ⊢ IndexedAxiomPresentations.equivalenceSentence i j := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h := (equivalence_models G (index i) (index j)).mp
    (consequence_iff.mp (Theory.Proof.sound hp) M inferInstance)
  suffices ∀ w : M, (IndexedAxiomPresentations.axiomPredicate i).val.Evalb ![w] ↔
      (IndexedAxiomPresentations.axiomPredicate j).val.Evalb ![w] by
    simpa [models_iff, IndexedAxiomPresentations.equivalenceSentence] using this
  intro w
  by_cases hw : (N).val.Evalb ![w]
  · exact (fiber_written G agree i w hw).symm.trans
      ((h (fromPolynomialWord bound w)).trans (fiber_written G agree j w hw))
  · exact iff_of_false (hw ∘ axiom_requires_sentence i w) (hw ∘ axiom_requires_sentence j w)

private theorem equivalence_refl (e : ℕ) : 𝗣𝗔 ⊢ equivalenceSentence G e e := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact (equivalence_models G e e).mpr fun _ => Iff.rfl

include agree in
private theorem equal_standard_fibers (i j : ℕ)
    (h : IndexedAxiomPresentations.standardAxioms i = IndexedAxiomPresentations.standardAxioms j)
    (z : ℕ) : (fiber G (index i)).val.Evalb ![z] ↔ (fiber G (index j)).val.Evalb ![z] :=
  (fiber_reading G agree i z).trans ((and_congr_right fun _ => Set.ext_iff.mp h
    (toPolynomialWord bound z)).trans (fiber_reading G agree j z).symm)

private theorem unequal_indices {e d : ℕ} (h : ¬ 𝗣𝗔 ⊢ equivalenceSentence G e d) : e ≠ d := by
  rintro rfl
  exact h (equivalence_refl G e)

include agree in
private theorem word_counterexample (i j : ℕ)
    (same : IndexedAxiomPresentations.standardAxioms i = IndexedAxiomPresentations.standardAxioms j)
    (unprovable : ¬ 𝗣𝗔 ⊢ IndexedAxiomPresentations.equivalenceSentence i j) :
    ∃ e d : ℕ, e ≠ d ∧
      (∀ z : ℕ, (fiber G e).val.Evalb ![z] ↔ (fiber G d).val.Evalb ![z]) ∧
      ¬ 𝗣𝗔 ⊢ equivalenceSentence G e d := by
  have hn : ¬ 𝗣𝗔 ⊢ equivalenceSentence G (index i) (index j) :=
    fun hp => unprovable (reflect_equivalence G agree i j hp)
  exact ⟨index i, index j, unequal_indices G (e := index i) (d := index j) hn,
    equal_standard_fibers G agree i j same, hn⟩

include agree in
theorem equal_standard_axioms_unprovable :
    ∃ e d : ℕ, e ≠ d ∧
      (∀ z : ℕ, (fiber G e).val.Evalb ![z] ↔ (fiber G d).val.Evalb ![z]) ∧
      ¬ 𝗣𝗔 ⊢ equivalenceSentence G e d := by
  obtain ⟨i, _, same, unprovable⟩ := IndexedAxiomPresentations.equal_standard_axioms_unprovable
  exact word_counterexample G agree i Kleene.emptyIndex same unprovable

end CategoricalEssentialIncompleteness.V46.ArithmeticWordAxiomPresentations
