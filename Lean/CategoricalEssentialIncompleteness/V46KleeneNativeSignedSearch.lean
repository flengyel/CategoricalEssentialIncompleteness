/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneSourceNumberedSignedSearch
public import CategoricalEssentialIncompleteness.V46KleeneIndexedSentences

/-! # The numeral-substitution morphism for a fixed computation numbering

The partial computations, diagonal formula and specialization function belong
to the specified numbering. A translation of the enumerated axiom domains lets
the arithmetic proof predicate use the generated family of proof objects.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
open CategoryTheory

namespace CategoricalEssentialIncompleteness.V46.KleeneIndexedTheories.NativeSignedSearch

open SyntacticPredicates NamedArithmeticSignature
open KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch

universe u v w

local notation "E" => ArithmeticIndexedAxioms.parameter
local notation "Sent" => ArithmeticIndexedAxioms.sentence
local notation "F" => PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 ℕ
local notation "pt" => NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ

/-- The first coordinate of the translation graph is its output. -/
def translatedProvability (I : 𝚺₁.Semisentence 2) : 𝚺₁.Semisentence 2 :=
  let P := ArithmeticUniformIndependent.provability
  .mkSigma “e z. ∃ j, !I.val j e ∧ !P.val j z”

theorem translated_fibers (I : 𝚺₁.Semisentence 2) (f : ℕ → ℕ)
    (hI : ∀ j e : ℕ, I.val.Evalb ![j, e] ↔ j = f e) :
    proofFibers (translatedProvability I) (fun e => ArithmeticUniformIndependent.gamma (f e)) := by
  intro e z
  have h : (translatedProvability I).val.Evalb ![e, z] ↔
      ArithmeticUniformIndependent.provability.val.Evalb ![f e, z] := by
    simp [translatedProvability, hI]
  apply h.trans
  simpa only [natCast_nat] using
    (ArithmeticIndexedProvability.printedProvability_numeral ℕ ArithmeticIndexedPAEnumeration.axiomCodes (f e) z)

/-- The native parameter morphism of Lemma 6.1 and the literal substitution morphism
of Section 8 compose in their own category. The functor evaluates both at ordinary
parameter points. -/
theorem source_category_signed_search {B : Type u} [Category.{v} B] {X Y : B}
    (interpretation : B ⥤ Type w) (point : ℕ → interpretation.obj X) (word : interpretation.obj Y → ℕ)
    (G : 𝚺₁.Semisentence 3) (d : ℕ) (P : 𝚺₁.Semisentence 2)
    (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G) (hd : 𝗣𝗔 ⊢ diagonalSentence G d)
    (a : ℕ) (ha : searchLaws G d P a) (s : ℕ → ℕ → ℕ)
    (section_eq : ∀ e x y : ℕ, G.val.Evalb ![s a e, x, y] ↔ G.val.Evalb ![a, ExponentialPairing.code e x, y])
    (hP : proofFibers P (KleeneIndexedTheories.axioms G))
    (g : X ⟶ X) (t : X ⟶ Y) (hg : ∀ e, interpretation.map g (point e) = point (s a e))
    (ht : ∀ n, word (interpretation.map t (point n)) = theta G d n) :
    ∃ q : X ⟶ Y, (∀ e, word (interpretation.map q (point e)) = theta G d (s a e)) ∧
      ∀ e, Entailment.Consistent (ArithmeticNamedProofConnectives.system (KleeneIndexedTheories.axioms G e)) →
        KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms G e) (word (interpretation.map q (point e))) := by
  have hv (e : ℕ) : word (interpretation.map (g ≫ t) (point e)) = theta G d (s a e) := by
    rw [Functor.map_comp_apply, hg, ht]
  refine ⟨g ≫ t, hv, ?_⟩
  intro e hc
  have hw := instance_word G d (s a e)
  exact ⟨instanceFormula G d (s a e), hw.2, hw.1.symm.trans (hv e).symm,
    independent_instance G d P hf hd a ha (KleeneIndexedTheories.axioms G) hP e
      (s a e) (KleeneIndexedTheories.extends_PA G e) hc (section_eq e)⟩

/-- Theorem 8.6 in the history presentation, with the sentence word obtained
by substituting into the formula for the specified diagonal program. -/
def IndependentSentenceAssignment (G : 𝚺₁.Semisentence 3) (d : ℕ) (n : ℕ → ℕ) : Prop :=
  ∃ q : E ⟶ Sent, (∀ e : ℕ, ((F).map q (pt e)).val.val = theta G d (n e)) ∧
    ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system (KleeneIndexedTheories.axioms G e)) →
      KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms G e) ((F).map q (pt e)).val.val

theorem sentence_morphism (G : 𝚺₁.Semisentence 3) (d : ℕ) (n : ℕ → ℕ) (hPR : Primrec n)
    (hi : ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system (KleeneIndexedTheories.axioms G e)) →
      ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (KleeneIndexedTheories.axioms G e)
        (instanceFormula G d (n e)) ∧
      ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (KleeneIndexedTheories.axioms G e)
        (.neg (instanceFormula G d (n e)))) :
    IndependentSentenceAssignment G d n := by
  obtain ⟨g, hg⟩ := KleeneIndexedTheories.parameter_morphism hPR
  let sub : E ⟶ Sent := NamedArithmeticLiteralTotal.theta (namedAlpha G d) (free_variables G d)
  let q : E ⟶ Sent := g ≫ sub
  have hv (e : ℕ) : ((F).map q (pt e)).val.val = theta G d (n e) := by
    change ((F).map (g ≫ sub) (pt e)).val.val = _
    rw [Functor.map_comp_apply, hg]
    exact NamedArithmeticLiteralTotal.canonical_value_at (namedAlpha G d) (free_variables G d) ℕ (n e)
  unfold IndependentSentenceAssignment
  refine ⟨q, hv, ?_⟩
  intro e hc
  have hw := instance_word G d (n e)
  rw [hv e]
  exact ⟨instanceFormula G d (n e), hw.2, hw.1.symm, hi e hc⟩

/-- If the two axiom predicates agree on every standard code and the indexed theory is
consistent, independence of the sentence in the translated theory implies independence in the indexed theory. -/
private theorem transport_instance (G : 𝚺₁.Semisentence 3) (d e j n : ℕ)
    (hAx : ∀ z : ℕ, (KleeneIndexedTheories.axioms G e).val.Evalb ![z] ↔
      (ArithmeticUniformIndependent.gamma j).val.Evalb ![z])
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system (KleeneIndexedTheories.axioms G e)))
    (hi : Entailment.Consistent (ArithmeticNamedProofConnectives.system (ArithmeticUniformIndependent.gamma j)) →
      ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (ArithmeticUniformIndependent.gamma j)
        (instanceFormula G d n) ∧
      ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (ArithmeticUniformIndependent.gamma j)
        (.neg (instanceFormula G d n))) :
    ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (KleeneIndexedTheories.axioms G e)
      (instanceFormula G d n) ∧
    ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (KleeneIndexedTheories.axioms G e)
      (.neg (instanceFormula G d n)) := by
  have h := hi ((KleeneIndexedTheories.consistent_iff hAx).mp hc)
  exact ⟨fun hp => h.1 ((KleeneIndexedTheories.derives_iff hAx _).mp hp),
    fun hn => h.2 ((KleeneIndexedTheories.derives_iff hAx _).mp hn)⟩

theorem translated_signed_search (G : 𝚺₁.Semisentence 3) (d : ℕ)
    (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G) (hd : 𝗣𝗔 ⊢ diagonalSentence G d)
    (I : 𝚺₁.Semisentence 2) (f : ℕ → ℕ) (hI : ∀ j e : ℕ, I.val.Evalb ![j, e] ↔ j = f e)
    (domains : ∀ e z : ℕ, (∃ y : ℕ, G.val.Evalb ![e, z, y]) ↔ ∃ y : ℕ, UniformTrace.graph.val.Evalb ![f e, z, y])
    (a : ℕ) (ha : searchLaws G d (translatedProvability I) a)
    (s : ℕ → ℕ → ℕ) (hs : Primrec₂ s)
    (section_eq : ∀ e x y : ℕ, G.val.Evalb ![s a e, x, y] ↔ G.val.Evalb ![a, ExponentialPairing.code e x, y]) :
    IndependentSentenceAssignment G d (s a) := by
  apply sentence_morphism G d (s a) (hs.comp (Primrec.const a) Primrec.id)
  intro e hc
  apply transport_instance G d e (f e) (s a e) (KleeneIndexedTheories.axioms_agree (domains e)) hc
  exact fun h => independent_instance G d (translatedProvability I) hf hd a ha
    (fun k => ArithmeticUniformIndependent.gamma (f k)) (translated_fibers I f hI) e (s a e)
    (ArithmeticIndexedPAEnumeration.fiber_extendsPA (f e)) h (section_eq e)

/-- At standard indices an enumeration of the ordinary unary partial recursive functions
already gives a program for the signed search. -/
theorem standard_enumeration (G : 𝚺₁.Semisentence 3) (d : ℕ)
    (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G)
    (hd : ∀ x y : ℕ, G.val.Evalb ![d, x, y] ↔ G.val.Evalb ![x, x, y])
    (I : 𝚺₁.Semisentence 2) (f : ℕ → ℕ) (hI : ∀ j e : ℕ, I.val.Evalb ![j, e] ↔ j = f e)
    (domains : ∀ e z : ℕ, (∃ y : ℕ, G.val.Evalb ![e, z, y]) ↔ ∃ y : ℕ, UniformTrace.graph.val.Evalb ![f e, z, y])
    (enumerates : ∀ c : Nat.Partrec.Code, ∃ a : ℕ, ∀ w z : ℕ, G.val.Evalb ![a, w, z] ↔ z ∈ c.eval w)
    (s : ℕ → ℕ → ℕ) (hs : Primrec₂ s)
    (section_eq : ∀ a e x y : ℕ, G.val.Evalb ![s a e, x, y] ↔ G.val.Evalb ![a, ExponentialPairing.code e x, y]) :
    ∃ a : ℕ, IndependentSentenceAssignment G d (s a) := by
  obtain ⟨a, ha⟩ := standard_realizer_of_enumeration G d (translatedProvability I) enumerates
  refine ⟨a, sentence_morphism G d (s a) (hs.comp (Primrec.const a) Primrec.id) ?_⟩
  intro e hc
  apply transport_instance G d e (f e) (s a e) (KleeneIndexedTheories.axioms_agree (domains e)) hc
  exact fun h => independent_of_standard_realization G d (translatedProvability I) hf hd a ha
    (fun k => ArithmeticUniformIndependent.gamma (f k)) (translated_fibers I f hI) e (s a e)
    (ArithmeticIndexedPAEnumeration.fiber_extendsPA (f e)) h (section_eq a e)

theorem bounded_signed_search (K : 𝚺₀.Semisentence 3) (U : Graph) (hu : 𝗣𝗔 ⊢ functionalSentence U)
    (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence (KleeneComputation.graph K U) d)
    (a : ℕ) (ha : searchLaws (KleeneComputation.graph K U) d (translatedProvability (KleeneComputation.indexGraph K U)) a)
    (S : 𝚺₁.Semisentence 3)
    (hS : 𝗣𝗔 ⊢ KleeneComputation.parameterSentence (KleeneComputation.graph K U) ExponentialPairing.graph S)
    (s : ℕ → ℕ → ℕ) (hs : Primrec₂ s) (hsval : ∀ e : ℕ, S.val.Evalb ![s a e, a, e]) :
    IndependentSentenceAssignment (KleeneComputation.graph K U) d (s a) :=
  translated_signed_search (KleeneComputation.graph K U) d (least_computation_functional K U hu) hd
    (KleeneComputation.indexGraph K U) (KleeneComputation.historyIndex K U)
    (KleeneComputation.indexGraph_eval K U)
    (fun e z => exists_congr fun y => (KleeneComputation.historyIndex_graph K U hu e z y).symm)
    a ha s hs (fun e => section_at (KleeneComputation.graph K U) S hS a e _ (hsval e))

/-- The arithmetized recursion theorem first supplies the diagonal program and
then supplies the signed search for that program's numeral-substitution formula. -/
theorem bounded_signed_search_of_recursion (K : 𝚺₀.Semisentence 3) (U : Graph)
    (hu : 𝗣𝗔 ⊢ functionalSentence U)
    (fixed : ∀ B : 𝚺₁.Semisentence 3, 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence B →
      ∃ i : ℕ, 𝗣𝗔 ⊢ KleeneComputation.recursionSentence (KleeneComputation.graph K U) B i)
    (s : ℕ → ℕ → ℕ) (hs : Primrec₂ s)
    (section_eq : ∀ a e x y : ℕ, (KleeneComputation.graph K U).val.Evalb ![s a e, x, y] ↔
      (KleeneComputation.graph K U).val.Evalb ![a, ExponentialPairing.code e x, y]) :
    ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence (KleeneComputation.graph K U) d) ∧
      searchLaws (KleeneComputation.graph K U) d (translatedProvability (KleeneComputation.indexGraph K U)) a ∧
      IndependentSentenceAssignment (KleeneComputation.graph K U) d (s a) := by
  let G := KleeneComputation.graph K U
  let I := KleeneComputation.indexGraph K U
  have hf := least_computation_functional K U hu
  obtain ⟨d, hd⟩ := diagonal_exists_of_recursion G hf fixed
  obtain ⟨a, ha⟩ := search_exists_of_recursion G d (translatedProvability I) fixed
  refine ⟨d, a, hd, ha, ?_⟩
  exact translated_signed_search G d hf hd I (KleeneComputation.historyIndex K U)
    (KleeneComputation.indexGraph_eval K U)
    (fun e z => exists_congr fun y => (KleeneComputation.historyIndex_graph K U hu e z y).symm)
    a ha s hs (section_eq a)

theorem bounded_standard_enumeration (K : 𝚺₀.Semisentence 3) (U : Graph) (hu : 𝗣𝗔 ⊢ functionalSentence U)
    (enumerates : ∀ c : Nat.Partrec.Code, ∃ i : ℕ, ∀ x y : ℕ,
      (KleeneComputation.graph K U).val.Evalb ![i, x, y] ↔ y ∈ c.eval x)
    (s : ℕ → ℕ → ℕ) (hs : Primrec₂ s)
    (section_eq : ∀ a e x y : ℕ, (KleeneComputation.graph K U).val.Evalb ![s a e, x, y] ↔
      (KleeneComputation.graph K U).val.Evalb ![a, ExponentialPairing.code e x, y]) :
    ∃ d a : ℕ, IndependentSentenceAssignment (KleeneComputation.graph K U) d (s a) := by
  let G := KleeneComputation.graph K U
  have hf := least_computation_functional K U hu
  obtain ⟨d, hd⟩ := standard_diagonal_of_enumeration G hf enumerates
  refine ⟨d, standard_enumeration G d hf hd (KleeneComputation.indexGraph K U)
    (KleeneComputation.historyIndex K U) (KleeneComputation.indexGraph_eval K U)
    (fun e z => exists_congr fun y => (KleeneComputation.historyIndex_graph K U hu e z y).symm)
    enumerates s hs section_eq⟩

/-- The equational compiler presents the source theory family for the graph of this
particular system of equations. Its published compiler graph has input first. -/
def equationalIndexGraph : 𝚺₁.Semisentence 2 :=
  let I := KleeneEquational.Arithmetization.compilerGraph
  .mkSigma “j e. !I.val e j”

theorem equational_signed_search (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence KleeneEquational.Arithmetization.graph d)
    (a : ℕ) (ha : searchLaws KleeneEquational.Arithmetization.graph d (translatedProvability equationalIndexGraph) a)
    (s : ℕ → ℕ → ℕ) (hs : Primrec₂ s)
    (section_eq : ∀ e x y : ℕ, KleeneEquational.Arithmetization.graph.val.Evalb ![s a e, x, y] ↔
      KleeneEquational.Arithmetization.graph.val.Evalb ![a, ExponentialPairing.code e x, y]) :
    IndependentSentenceAssignment KleeneEquational.Arithmetization.graph d (s a) := by
  have hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence KleeneEquational.Arithmetization.graph := by
    apply complete.{0} 𝗣𝗔
    intro M _ _
    simpa [models_iff, KleeneComputation.functionalFamilySentence] using
      (KleeneEquational.Arithmetization.functional (M := M))
  exact translated_signed_search KleeneEquational.Arithmetization.graph d hf hd
    equationalIndexGraph (KleeneEquational.Arithmetization.compile (M := ℕ)) (fun j e => by simp [equationalIndexGraph])
    (fun e z => exists_congr fun y => (KleeneEquational.Arithmetization.compile_eval e z y).symm)
    a ha s hs section_eq

end CategoricalEssentialIncompleteness.V46.KleeneIndexedTheories.NativeSignedSearch
