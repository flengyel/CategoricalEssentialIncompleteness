/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneSourceDiagonalProofBounds
public import CategoricalEssentialIncompleteness.V46ArithmeticUniformPredicates

/-! # The signed search at its own specialized diagonal

The two PA laws in the proof of Theorem 8.6 choose a single program before
any theory index or consistency hypothesis. The search uses the word of the
chosen source formula at every occurrence of provability.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch FailureOfComposition.ConcreteEvaluator

namespace CategoricalEssentialIncompleteness.V46.KleeneComputation.SignedSearch

open SyntacticPredicates NamedArithmeticSignature DiagonalProofBounds

variable (G : 𝚺₁.Semisentence 3) (d : ℕ) (P : 𝚺₁.Semisentence 2)

abbrev positive := ArithmeticUniformSearch.positive P (namedAlpha G d)
abbrev negative := ArithmeticUniformSearch.negative P (namedAlpha G d)
abbrev signedRelation := ArithmeticUniformSearch.reversedRelation (positive G d P) (negative G d P)

def soundSentence (a : ℕ) : ArithmeticSentence :=
  let Pair := ExponentialPairing.graph
  let R := signedRelation G d P
  “∀ e x w z, !Pair.val w e x → !G.val !!(a) w z → !R.val e x z”

def domainSentence (a : ℕ) : ArithmeticSentence :=
  let Pair := ExponentialPairing.graph
  let C := positive G d P
  let N := negative G d P
  “∀ e x w, !Pair.val w e x → ((∃ z, !G.val !!(a) w z) ↔ (!C.val e x ∨ !N.val e x))”

def searchLaws (a : ℕ) : Prop :=
  (𝗣𝗔 ⊢ soundSentence G d P a) ∧ (𝗣𝗔 ⊢ domainSentence G d P a)

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem sound_at (a : ℕ) (ha : searchLaws G d P a) (e x z : M)
    (hz : G.val.Evalb ![(a : M), ExponentialPairing.code e x, z]) :
    (signedRelation G d P).val.Evalb ![e, x, z] := by
  have h := consequence_iff.mp (Theory.Proof.sound ha.1) M inferInstance
  have h' : ∀ e x w z : M, ExponentialPairing.graph.val.Evalb ![w, e, x] →
      G.val.Evalb ![(a : M), w, z] → (signedRelation G d P).val.Evalb ![e, x, z] := by
    simpa [models_iff, soundSentence, numeral_eq_natCast_app] using h
  exact h' e x _ z ((ExponentialPairing.graph_eval _ e x).mpr rfl) hz

theorem domain_at (a : ℕ) (ha : searchLaws G d P a) (e x : M) :
    (∃ z : M, G.val.Evalb ![(a : M), ExponentialPairing.code e x, z]) ↔
      (positive G d P).val.Evalb ![e, x] ∨ (negative G d P).val.Evalb ![e, x] := by
  have h := consequence_iff.mp (Theory.Proof.sound ha.2) M inferInstance
  have h' : ∀ e x w : M, ExponentialPairing.graph.val.Evalb ![w, e, x] →
      ((∃ z : M, G.val.Evalb ![(a : M), w, z]) ↔
        (positive G d P).val.Evalb ![e, x] ∨ (negative G d P).val.Evalb ![e, x]) := by
    simpa [models_iff, domainSentence, numeral_eq_natCast_app] using h
  exact h' e x _ ((ExponentialPairing.graph_eval _ e x).mpr rfl)

theorem exact_at (a : ℕ) (ha : searchLaws G d P a) (e : M)
    (disjoint : ∀ x : M, ¬ ((positive G d P).val.Evalb ![e, x] ∧ (negative G d P).val.Evalb ![e, x]))
    (x z : M) : G.val.Evalb ![(a : M), ExponentialPairing.code e x, z] ↔
      (signedRelation G d P).val.Evalb ![e, x, z] := by
  constructor
  · exact sound_at G d P a ha e x z
  · intro hz
    have hdom := (ArithmeticUniformSearch.relation_domain (positive G d P) (negative G d P) e x).mp ⟨z, hz⟩
    obtain ⟨y, hy⟩ := (domain_at G d P a ha e x).mpr hdom
    have he := ArithmeticUniformSearch.relation_functional_at (positive G d P) (negative G d P)
      e disjoint x y z (sound_at G d P a ha e x y hy) hz
    exact he ▸ hy

end Models

/-- The graph returns the output of the first successful search for a coded output and witness. -/
def searchGraph : Graph := eventualGraph (ArithmeticUniformSearch.index (positive G d P) (negative G d P))

theorem searchGraph_functional : 𝗣𝗔 ⊢ functionalSentence (searchGraph G d P) :=
  eventualGraph_functional _

theorem laws_of_realization (a : ℕ)
    (ha : 𝗣𝗔 ⊢ uniformSentence (KleeneComputation.programSection G a) (searchGraph G d P)) :
    searchLaws G d P a := by
  have uniform {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (w z : M) :
      G.val.Evalb ![(a : M), w, z] ↔ (searchGraph G d P).val.Evalb ![w, z] := by
    have h := consequence_iff.mp (Theory.Proof.sound ha) M inferInstance
    rw [models_iff, uniformSentence_eval] at h
    simpa [KleeneComputation.programSection, numeral_eq_natCast_app] using h w z
  constructor
  · apply complete.{0} 𝗣𝗔
    intro M _ _
    have h (e x w z : M) (hw : ExponentialPairing.graph.val.Evalb ![w, e, x])
        (hz : G.val.Evalb ![(a : M), w, z]) : (signedRelation G d P).val.Evalb ![e, x, z] := by
      obtain rfl := (ExponentialPairing.graph_eval w e x).mp hw
      exact ArithmeticUniformSearch.search_sound_at _ _ e x z ((uniform _ _).mp hz)
    simpa [models_iff, soundSentence, numeral_eq_natCast_app] using h
  · apply complete.{0} 𝗣𝗔
    intro M _ _
    have h (e x w : M) (hw : ExponentialPairing.graph.val.Evalb ![w, e, x]) :
        (∃ z : M, G.val.Evalb ![(a : M), w, z]) ↔
          (positive G d P).val.Evalb ![e, x] ∨ (negative G d P).val.Evalb ![e, x] := by
      obtain rfl := (ExponentialPairing.graph_eval w e x).mp hw
      exact (exists_congr fun z => uniform _ z).trans
        (ArithmeticUniformSearch.search_domain_at _ _ e x)
    simpa [models_iff, domainSentence, numeral_eq_natCast_app] using h

/-- Montagna's use of Feferman's theorem on p. 109 gives the required instance
at the single functional graph of this signed search. -/
theorem search_exists_of_recursion
    (fixed : ∀ B : 𝚺₁.Semisentence 3, 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence B →
      ∃ i : ℕ, 𝗣𝗔 ⊢ KleeneComputation.recursionSentence G B i) :
    ∃ a : ℕ, searchLaws G d P a := by
  obtain ⟨a, ha⟩ := KleeneComputation.realization_of_recursion G fixed
    (searchGraph G d P) (searchGraph_functional G d P)
  exact ⟨a, laws_of_realization G d P a ha⟩

theorem section_at (S : 𝚺₁.Semisentence 3)
    (hs : 𝗣𝗔 ⊢ KleeneComputation.parameterSentence G ExponentialPairing.graph S)
    (a e n : ℕ) (hn : S.val.Evalb ![n, a, e]) (x y : ℕ) :
    G.val.Evalb ![n, x, y] ↔ G.val.Evalb ![a, ExponentialPairing.code e x, y] := by
  have h := consequence_iff.mp (Theory.Proof.sound hs) ℕ inferInstance
  have h' : (∀ i e : ℕ, ∃ j : ℕ, S.val.Evalb ![j, i, e]) ∧
      ∀ i e j p x y : ℕ, S.val.Evalb ![j, i, e] → ExponentialPairing.graph.val.Evalb ![p, e, x] →
        (G.val.Evalb ![j, x, y] ↔ G.val.Evalb ![i, p, y]) := by
    simpa [models_iff, KleeneComputation.parameterSentence] using h
  exact h'.2 a e n _ x y hn ((ExponentialPairing.graph_eval _ e x).mpr rfl)

abbrev theoremCarrier (A : Carrier) : Carrier :=
  SyntacticGeneratedAxioms.literalTheoremCarrier 𝗣𝗔 variableSymbols functionSymbols relationSymbols bound A

def proofFibers (A : ℕ → Carrier) : Prop :=
  ∀ e z : ℕ, P.val.Evalb ![e, z] ↔ (theoremCarrier (A e)).val.Evalb ![z]

theorem positive_fiber (A : ℕ → Carrier) (hP : proofFibers P A) (e n : ℕ) :
    (positive G d P).val.Evalb ![e, n] ↔ (NamedArithmeticProofSearch.positive (A e) (namedAlpha G d)).val.Evalb ![n] :=
  (ArithmeticUniformSearch.positive_eval ℕ P (namedAlpha G d) e n).trans
    ((hP e _).trans (NamedArithmeticProofSearch.positive_eval ℕ (A e) (namedAlpha G d) n).symm)

theorem negative_fiber (A : ℕ → Carrier) (hP : proofFibers P A) (e n : ℕ) :
    (negative G d P).val.Evalb ![e, n] ↔ (NamedArithmeticProofSearch.negative (A e) (namedAlpha G d)).val.Evalb ![n] :=
  (ArithmeticUniformSearch.negative_eval ℕ P (namedAlpha G d) e n).trans
    ((hP e _).trans
      (NamedArithmeticProofSearch.negative_eval_word ℕ (A e) (namedAlpha G d) (free_variables G d) n).symm)

theorem fiber_disjoint (A : ℕ → Carrier) (hP : proofFibers P A)
    (e : ℕ) (hA : ArithmeticNamedAxiomComparison.ExtendsPA (A e))
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system (A e))) (n : ℕ) :
    ¬ ((positive G d P).val.Evalb ![e, n] ∧ (negative G d P).val.Evalb ![e, n]) := by
  rintro ⟨hp, hn⟩
  apply NamedGammaEvidenceSoundness.standard_sentence_evidence_disjoint (A e) hA hc
    (theta G d n) (NamedArithmeticFixedSubstitution.value_sentence (M := ℕ)
      (namedAlpha G d) (free_variables G d) n)
  exact ⟨(hP e _).mp ((ArithmeticUniformSearch.positive_eval ℕ P (namedAlpha G d) e n).mp hp),
    (hP e _).mp ((ArithmeticUniformSearch.negative_eval ℕ P (namedAlpha G d) e n).mp hn)⟩

theorem independent_of_row (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G)
    (hd : ∀ x y : ℕ, G.val.Evalb ![d, x, y] ↔ G.val.Evalb ![x, x, y])
    (A : ℕ → Carrier) (hP : proofFibers P A) (e n : ℕ)
    (hA : ArithmeticNamedAxiomComparison.ExtendsPA (A e))
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system (A e)))
    (row : ∀ y : ℕ, G.val.Evalb ![n, n, y] ↔
      ((positive G d P).val.Evalb ![e, n] ∧ y = 2 * n + 1) ∨ ((negative G d P).val.Evalb ![e, n] ∧ y = 2 * n)) :
    ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (A e) (instanceFormula G d n) ∧
    ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (A e) (.neg (instanceFormula G d n)) := by
  have disj := fiber_disjoint G d P A hP e hA hc
  have p (h : SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (A e) (instanceFormula G d n)) :
      (positive G d P).val.Evalb ![e, n] := (positive_fiber G d P A hP e n).mpr
    (ArithmeticInternalComparison.native_instance_positive (A e) (alpha G d).val n h)
  have m (h : SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (A e) (.neg (instanceFormula G d n))) :
      (negative G d P).val.Evalb ![e, n] := (negative_fiber G d P A hP e n).mpr
    (ArithmeticInternalComparison.native_instance_negative (A e) (alpha G d).val n h)
  constructor
  · intro h
    have hp := p h
    have hb := beta_of_odd_self_standard G d hd n n ((row _).mpr (Or.inl ⟨hp, rfl⟩))
    exact disj n ⟨hp, m (negative_derivation G d hf (A e) hA n hb)⟩
  · intro h
    have hn := m h
    have he := alpha_of_even_self_standard G d hd n n ((row _).mpr (Or.inr ⟨hn, rfl⟩))
    exact disj n ⟨p (positive_derivation G d (A e) hA n he), hn⟩

theorem independent_instance (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G)
    (hd : 𝗣𝗔 ⊢ diagonalSentence G d) (a : ℕ) (ha : searchLaws G d P a)
    (A : ℕ → Carrier) (hP : proofFibers P A) (e n : ℕ)
    (hA : ArithmeticNamedAxiomComparison.ExtendsPA (A e))
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system (A e)))
    (section_eq : ∀ x y : ℕ, G.val.Evalb ![n, x, y] ↔ G.val.Evalb ![a, ExponentialPairing.code e x, y]) :
    ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (A e) (instanceFormula G d n) ∧
    ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (A e) (.neg (instanceFormula G d n)) := by
  apply independent_of_row G d P hf (by simpa only [natCast_nat] using diagonal_eval G d hd (M := ℕ)) A hP e n hA hc
  intro y
  apply (section_eq n y).trans
  simpa only [natCast_nat] using
    (exact_at G d P a ha e (fiber_disjoint G d P A hP e hA hc) n y).trans
      (ArithmeticUniformSearch.reversedRelation_eval _ _ e n y)

/-- An enumeration of the unary partial recursive functions supplies an ordinary
index for the single partial function used by this standard argument. -/
theorem standard_realizer_of_enumeration
    (enumerates : ∀ c : Nat.Partrec.Code, ∃ a : ℕ, ∀ w z : ℕ, G.val.Evalb ![a, w, z] ↔ z ∈ c.eval w) :
    ∃ a : ℕ, ∀ w z : ℕ, G.val.Evalb ![a, w, z] ↔ (searchGraph G d P).val.Evalb ![w, z] := by
  let i := ArithmeticUniformSearch.index (positive G d P) (negative G d P)
  obtain ⟨a, ha⟩ := enumerates (Denumerable.ofNat Nat.Partrec.Code i)
  exact ⟨a, fun w z => (ha w z).trans (eventualGraph_adequate i w z).symm⟩

theorem standard_diagonal_of_enumeration (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G)
    (enumerates : ∀ c : Nat.Partrec.Code, ∃ i : ℕ, ∀ x y : ℕ, G.val.Evalb ![i, x, y] ↔ y ∈ c.eval x) :
    ∃ d : ℕ, ∀ x y : ℕ, G.val.Evalb ![d, x, y] ↔ G.val.Evalb ![x, x, y] := by
  let i := SyntacticSearch.searchIndex (diagonalGraph G)
  have hu := SyntacticSearch.search_uniform_of_functional 𝗣𝗔 (diagonalGraph G) (diagonalGraph_functional G hf)
  have h := consequence_iff.mp (Theory.Proof.sound hu) ℕ inferInstance
  rw [models_iff, uniformSentence_eval] at h
  obtain ⟨d, hd⟩ := enumerates (Denumerable.ofNat Nat.Partrec.Code i)
  refine ⟨d, fun x y => (hd x y).trans ((eventualGraph_adequate i x y).symm.trans ?_)⟩
  change (eventualGraph (SyntacticSearch.searchIndex (diagonalGraph G))).val.Evalb ![x, y] ↔ _
  exact (h x y).trans (by simp [diagonalGraph])

theorem independent_of_standard_realization (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G)
    (hd : ∀ x y : ℕ, G.val.Evalb ![d, x, y] ↔ G.val.Evalb ![x, x, y]) (a : ℕ)
    (ha : ∀ w z : ℕ, G.val.Evalb ![a, w, z] ↔ (searchGraph G d P).val.Evalb ![w, z])
    (A : ℕ → Carrier) (hP : proofFibers P A) (e n : ℕ)
    (hA : ArithmeticNamedAxiomComparison.ExtendsPA (A e))
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system (A e)))
    (section_eq : ∀ x y : ℕ, G.val.Evalb ![n, x, y] ↔ G.val.Evalb ![a, ExponentialPairing.code e x, y]) :
    ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (A e) (instanceFormula G d n) ∧
    ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (A e) (.neg (instanceFormula G d n)) := by
  apply independent_of_row G d P hf hd A hP e n hA hc
  intro y
  exact (section_eq n y).trans ((ha _ y).trans
    ((ArithmeticUniformSearch.search_exact_at _ _ e (fiber_disjoint G d P A hP e hA hc) n y).trans
      (ArithmeticUniformSearch.reversedRelation_eval _ _ e n y)))

theorem assignment (hf : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G)
    (hd : 𝗣𝗔 ⊢ diagonalSentence G d) (a : ℕ) (ha : searchLaws G d P a)
    (S : 𝚺₁.Semisentence 3) (hs : 𝗣𝗔 ⊢ KleeneComputation.parameterSentence G ExponentialPairing.graph S)
    (s : ℕ → ℕ → ℕ) (hsPR : Primrec₂ s) (hsval : ∀ e : ℕ, S.val.Evalb ![s a e, a, e])
    (A : ℕ → Carrier) (hP : proofFibers P A) (hA : ∀ e, ArithmeticNamedAxiomComparison.ExtendsPA (A e)) :
    ∃ q : ℕ → ℕ, Primrec q ∧ (∀ e, q e = theta G d (s a e)) ∧
      (∀ e, NamedArithmeticLiteralTotal.literalPredicate.val.Evalb ![q e]) ∧
      ∀ e, Entailment.Consistent (ArithmeticNamedProofConnectives.system (A e)) →
        ∃ φ : Formula, φ.freeVariables = [] ∧ formulaCode φ = q e ∧
          ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (A e) φ ∧
          ¬ SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (A e) (.neg φ) := by
  let q (e : ℕ) := theta G d (s a e)
  refine ⟨q, (theta_primrec G d).comp (hsPR.comp (Primrec.const a) Primrec.id), fun _ => rfl, ?_, ?_⟩
  · exact fun e => NamedArithmeticFixedSubstitution.value_sentence (M := ℕ) (namedAlpha G d)
      (free_variables G d) (s a e)
  · intro e hc
    have hw := instance_word G d (s a e)
    exact ⟨instanceFormula G d (s a e), hw.2, hw.1.symm,
      independent_instance G d P hf hd a ha A hP e (s a e) (hA e) hc
        (section_at G S hs a e _ (hsval e))⟩

end CategoricalEssentialIncompleteness.V46.KleeneComputation.SignedSearch
