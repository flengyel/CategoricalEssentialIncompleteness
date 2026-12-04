/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticWordSentences
public import CategoricalEssentialIncompleteness.V46KleeneOriginalPresentation
public import CategoricalEssentialIncompleteness.V46PourElPresentation

/-! # The uniform independent sentence in arithmetic word coordinates

An index enumerating extra axioms tests the constructor-record word of a
sentence. The auxiliary proof enumeration converts each internal formula
to that word before running the indexed program. The parameter of the
single signed search is the original index of the theory. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
open CategoryTheory

namespace CategoricalEssentialIncompleteness.V46.ArithmeticWordSelector
open NamedArithmeticSignature SyntacticPredicates SyntaxLabelRecords ArithmeticWordSentences
open KleeneEquational KleeneEquational.PrimeCoordinates
open KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch
open KleeneIndexedTheories.NativeSignedSearch

variable (G : 𝚺₁.Semisentence 3)

def programOnWords : 𝚺₁.Semisentence 3 :=
  let W := fromWordGraph bound
  .mkSigma “e w y. ∃ z, !W.val z w ∧ !G.val e z y”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

@[simp] theorem programOnWords_eval (e w y : M) : (programOnWords G).val.Evalb ![e,w,y] ↔
    G.val.Evalb ![e,fromPolynomialWord bound w,y] := by simp [programOnWords]

theorem functional (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) {e w y v : M}
    (hy : G.val.Evalb ![e,w,y]) (hv : G.val.Evalb ![e,w,v]) : y = v :=
  computation_functional ((ChosenTrace.agreement_at G agree e w y).mp hy)
    ((ChosenTrace.agreement_at G agree e w v).mp hv)

theorem programOnWords_functional (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) {e w y v : M}
    (hy : (programOnWords G).val.Evalb ![e,w,y]) (hv : (programOnWords G).val.Evalb ![e,w,v]) : y = v :=
  functional G agree ((programOnWords_eval G e w y).mp hy) ((programOnWords_eval G e w v).mp hv)

theorem history_fiber (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) (e w y : M) :
    UniformTrace.graph.val.Evalb ![historyIndex (programOnWords G) e,w,y] ↔
      G.val.Evalb ![e,fromPolynomialWord bound w,y] :=
  (historyIndex_fiber _ (programOnWords_functional G agree) e w y).trans (programOnWords_eval G e w y)

end Models

theorem functional_PA (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence G := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,KleeneComputation.functionalFamilySentence] using
    (fun (e x y v : M) => @functional G M _ _ agree e x y v)

abbrev gamma (e : ℕ) : Carrier := ArithmeticUniformIndependent.gamma (historyIndex (programOnWords G) e)

theorem axiom_at (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) (e : ℕ) (φ : NamedArithmeticSignature.Formula) :
    (gamma G e).val.Evalb ![formulaCode φ] ↔ φ.freeVariables = [] ∧
      (ArithmeticNamedAxiomComparison.PAAxiom φ ∨ ∃ y : ℕ, G.val.Evalb ![e,ArithmeticWordCodes.word φ,y]) := by
  rw [ArithmeticIndexedAxioms.fiberAxioms_eval,ArithmeticIndexedPAEnumeration.sentence_formulaCode]
  apply and_congr_right
  intro _
  apply or_congr
  · rw [ArithmeticIndexedPAEnumeration.axiomCodes_standard]
    exact ⟨fun ⟨ψ,hψ,hc⟩ => NamedPostfixEncoding.formulaCode_injective hc ▸ hψ,fun h => ⟨φ,h,rfl⟩⟩
  · exact exists_congr fun y => by
      simpa only [natCast_nat, ArithmeticWordCodes.word] using history_fiber G agree e (formulaCode φ) y

def provability := translatedProvability (historyIndexGraph (programOnWords G))

theorem proof_fibers : proofFibers (provability G) (gamma G) :=
  translated_fibers _ _ (historyIndexGraph_eval (programOnWords G))

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem index_cast (e : ℕ) :
    ((historyIndex (programOnWords G) e : ℕ) : M) = historyIndex (programOnWords G) (e : M) := by
  let j := historyIndex (programOnWords G) e
  let I := historyIndexGraph (programOnWords G)
  have hj : I.val.Evalb ![j,e] := (historyIndexGraph_eval _ _ _).mpr rfl
  have h := NamedArithmeticStandardCodes.sigmaOne_natCast (M := M) I ![j,e] hj
  have cast : (Nat.cast ∘ (![j,e] : Fin 2 → ℕ) : Fin 2 → M) = ![(j : M),(e : M)] := by
    funext i
    fin_cases i <;> rfl
  rw [cast] at h
  exact (historyIndexGraph_eval _ _ _).mp h

theorem provability_numeral (e : ℕ) (w : M) :
    (provability G).val.Evalb ![(e : M),w] ↔ (theoremCarrier (gamma G e)).val.Evalb ![w] := by
  have h := ArithmeticIndexedProvability.printedProvability_numeral M ArithmeticIndexedPAEnumeration.axiomCodes
    (historyIndex (programOnWords G) e) w
  rw [index_cast G e] at h
  simpa [provability,translatedProvability] using h

end Models

/-- In the manuscript axiom predicate the very same word is tested for
sentencehood and supplied to the program with parameter `e`. -/
def wordAxioms : 𝚺₁.Semisentence 2 :=
  let S := ArithmeticWordSentences.predicate
  let R := toWordGraph bound
  let A := ArithmeticIndexedPAEnumeration.axiomCodes
  .mkSigma “e z. !S.val z ∧ ((∃ w, !R.val w z ∧ !A.val w) ∨ ∃ y, !G.val e z y)”

theorem wordAxioms_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e z : M) :
    (wordAxioms G).val.Evalb ![e,z] ↔ ArithmeticWordSentences.predicate.val.Evalb ![z] ∧
      (ArithmeticIndexedPAEnumeration.axiomCodes.val.Evalb ![toPolynomialWord bound z] ∨
        ∃ y : M, G.val.Evalb ![e,z,y]) := by simp [wordAxioms]

theorem axiom_fiber (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) {M : Type} [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e : ℕ) (z : M) : (wordAxioms G).val.Evalb ![(e : M),z] ↔
      ∃ w : M, (gamma G e).val.Evalb ![w] ∧ z = fromPolynomialWord bound w := by
  have ax (w : M) : (gamma G e).val.Evalb ![w] ↔
      ArithmeticIndexedAxioms.sentencePredicate.val.Evalb ![w] ∧
        (ArithmeticIndexedPAEnumeration.axiomCodes.val.Evalb ![w] ∨
          ∃ y : M, G.val.Evalb ![(e : M),fromPolynomialWord bound w,y]) := by
    rw [ArithmeticIndexedAxioms.fiberAxioms_eval, index_cast G e]
    exact and_congr_right fun _ => or_congr Iff.rfl (exists_congr fun y => history_fiber G agree _ w y)
  have equation : (wordAxioms G).val.Evalb ![(e : M),z] ↔
      (∃ w : M, ArithmeticIndexedAxioms.sentencePredicate.val.Evalb ![w] ∧ z = fromPolynomialWord bound w) ∧
        (ArithmeticIndexedPAEnumeration.axiomCodes.val.Evalb ![toPolynomialWord bound z] ∨
          ∃ y : M, G.val.Evalb ![(e : M),z,y]) := by simp [wordAxioms]
  rw [equation]
  constructor
  · rintro ⟨⟨w,hs,rfl⟩,h⟩
    rw [read_written w hs] at h
    exact ⟨w,(ax w).mpr ⟨hs,h⟩,rfl⟩
  · rintro ⟨w,h,rfl⟩
    obtain ⟨hs,ha⟩ := (ax w).mp h
    exact ⟨⟨w,hs,rfl⟩,by simpa only [read_written w hs] using ha⟩

/-- Uniform provability on printed words is the image of the uniform proof
predicate under the isomorphism of sentence objects. -/
def wordProvability : 𝚺₁.Semisentence 2 :=
  let S := ArithmeticWordSentences.predicate
  let R := toWordGraph bound
  let P := provability G
  .mkSigma “e z. !S.val z ∧ ∃ w, !R.val w z ∧ !P.val e w”

/-- The numeral fiber agrees in PA on every internal sentence code. -/
theorem wordProvability_numeral {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e : ℕ) (z : M) :
    (wordProvability G).val.Evalb ![(e : M),z] ↔ ArithmeticWordSentences.predicate.val.Evalb ![z] ∧
      (theoremCarrier (gamma G e)).val.Evalb ![toPolynomialWord bound z] := by
  simp [wordProvability,provability_numeral]

theorem wordProvability_at (e : ℕ) (φ : NamedArithmeticSignature.Formula) (closed : φ.freeVariables = []) :
    (wordProvability G).val.Evalb ![e,ArithmeticWordCodes.word φ] ↔
      (theoremCarrier (gamma G e)).val.Evalb ![formulaCode φ] := by
  have hs := (predicate_standard _).mpr ((ArithmeticWordCodes.word_mem_sentenceCodes φ).mpr closed)
  simpa [wordProvability,hs,ArithmeticWordCodes.read_word] using proof_fibers G e (formulaCode φ)

def searchIndex (d : ℕ) : ℕ := EquationalParameters.program (searchGraph G d (provability G))

theorem search_laws (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) (d : ℕ) :
    searchLaws G d (provability G) (searchIndex G d) :=
  laws_of_realization G d (provability G) (searchIndex G d)
    (ChosenTrace.realization G agree _ (searchGraph_functional G d (provability G)))

/-- Totality of the selector uses no consistency hypothesis. Both exclusions
refer to the original index and the two printed sentence codes. -/
def AssignmentFor (P : 𝚺₁.Semisentence 2) (d a : ℕ) : Prop :=
  searchLaws G d P a ∧
  (∀ e : ℕ, code (PrintedSentenceMorphism.interpretation.map (selector G d a)
      (PrintedSentenceMorphism.point e)) = thetaWord G d (EquationalParameters.specialize a e)) ∧
  ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system (gamma G e)) →
    let s := thetaWord G d (EquationalParameters.specialize a e)
    s ∉ ArithmeticWordCodes.theoremCodes (gamma G e) ∧
      ArithmeticWordCodes.negate s ∉ ArithmeticWordCodes.theoremCodes (gamma G e)

abbrev Assignment := AssignmentFor G (provability G)

theorem assignment_for (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G)
    (P : 𝚺₁.Semisentence 2) (fibers : proofFibers P (gamma G))
    (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence G d) (a : ℕ) (ha : searchLaws G d P a) : AssignmentFor G P d a := by
  refine ⟨ha,selector_value G d a,?_⟩
  intro e hc
  let n := EquationalParameters.specialize a e
  have section_eq (x y : ℕ) : G.val.Evalb ![n,x,y] ↔ G.val.Evalb ![a,ExponentialPairing.code e x,y] :=
    (ChosenTrace.agreement_at G agree n x y).trans
      ((EquationalParameters.specialize_eval a e x y).trans (ChosenTrace.agreement_at G agree a _ y).symm)
  have extendsPA := ArithmeticIndexedPAEnumeration.fiber_extendsPA (historyIndex (programOnWords G) e)
  have hi := independent_instance G d P (functional_PA G agree) hd a ha
    (gamma G) fibers e n extendsPA hc section_eq
  let φ := instanceFormula G d n
  have closed : φ.freeVariables = [] := (instance_word G d n).2
  have row (y : ℕ) : G.val.Evalb ![n,n,y] ↔
      ((positive G d P).val.Evalb ![e,n] ∧ y = 2*n+1) ∨
      ((negative G d P).val.Evalb ![e,n] ∧ y = 2*n) := by
    apply (section_eq n y).trans
    simpa only [natCast_nat] using
      (exact_at G d P a ha e (fiber_disjoint G d P _ fibers e extendsPA hc) n y).trans
        (ArithmeticUniformSearch.reversedRelation_eval _ _ e n y)
  have diagonal (x y : ℕ) : G.val.Evalb ![d,x,y] ↔ G.val.Evalb ![x,x,y] := by
    simpa only [natCast_nat] using diagonal_eval G d hd x y
  change ArithmeticWordCodes.word φ ∉ _ ∧ ArithmeticWordCodes.negate (ArithmeticWordCodes.word φ) ∉ _
  rw [ArithmeticWordCodes.negate_formula,ArithmeticWordCodes.word_theorem_iff _ φ closed,
    ArithmeticWordCodes.word_theorem_iff _ (.neg φ) closed]
  constructor
  · intro hp
    have ht := (fibers e _).mpr hp
    have hpos : (positive G d P).val.Evalb ![e,n] := by
      apply (ArithmeticUniformSearch.positive_eval ℕ _ _ e n).mpr
      change P.val.Evalb ![e,theta G d n]
      rwa [(instance_word G d n).1]
    exact hi.2 (negative_derivation G d (functional_PA G agree) _ extendsPA n
      (beta_of_odd_self_standard G d diagonal n n ((row _).mpr (Or.inl ⟨hpos,rfl⟩))))
  · intro hn
    have ht := (fibers e _).mpr hn
    have hneg : (negative G d P).val.Evalb ![e,n] := by
      apply (ArithmeticUniformSearch.negative_eval ℕ _ _ e n).mpr
      change P.val.Evalb ![e,NamedArithmeticProofSearch.negationWord ℕ (theta G d n)]
      rwa [(instance_word G d n).1,NamedArithmeticProofSearch.negationWord_formulaCode]
    exact hi.1 (positive_derivation G d _ extendsPA n
      (alpha_of_even_self_standard G d diagonal n n ((row _).mpr (Or.inr ⟨hneg,rfl⟩))))

theorem assignment_at_diagonal (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G)
    (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence G d) : Assignment G d (searchIndex G d) :=
  assignment_for G agree (provability G) (proof_fibers G) d hd (searchIndex G d) (search_laws G agree d)

theorem exists_assignment (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) :
    ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence G d) ∧ Assignment G d a := by
  obtain ⟨d,_,hd,_,_⟩ := ChosenTrace.independent_assignment G agree
  exact ⟨d,searchIndex G d,hd,assignment_at_diagonal G agree d hd⟩

theorem original_assignment :
    ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence OriginalTrace.graph d) ∧ Assignment OriginalTrace.graph d a :=
  exists_assignment _ OriginalTrace.agreement_PA

theorem assignment_of_least (C : 𝚺₀.Semisentence 3) (R : 𝚺₀.Semisentence 2)
    (laws : 𝗣𝗔 ⊢ OriginalTrace.leastPresentationLaws C R) :
    ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence (OriginalTrace.presentation C R) d) ∧
      Assignment (OriginalTrace.presentation C R) d a :=
  exists_assignment _ (OriginalTrace.agreement_of_least_presentation C R laws)

namespace EffectiveExtension
open PourElPresentation

abbrev PAAxioms := PourElPresentation.axioms ArithmeticIndexedPAEnumeration.axiomCodes

/-- The halting set of the given index, in the arithmetic word numbering. -/
def Enumerates (W : Set Sentence) (e : ℕ) : Prop :=
  ∀ z : ℕ, (∃ y : ℕ, G.val.Evalb ![e,z,y]) ↔
    ∃ s ∈ W, ArithmeticWordCodes.word s.val = z

theorem axiom_set (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) {W : Set Sentence} {e : ℕ}
    (he : Enumerates G W e) : PourElPresentation.axioms (gamma G e) = PAAxioms ∪ W := by
  ext s
  change (gamma G e).val.Evalb ![formulaCode s.val] ↔ _ ∨ _
  rw [axiom_at G agree e, and_iff_right s.property, he]
  apply or_congr
  · change _ ↔ ArithmeticIndexedPAEnumeration.axiomCodes.val.Evalb ![formulaCode s.val]
    rw [ArithmeticIndexedPAEnumeration.axiomCodes_standard]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨t,ht,h⟩ => NamedPostfixEncoding.formulaCode_injective h ▸ ht⟩
  · constructor
    · rintro ⟨t,ht,h⟩
      exact (Subtype.ext (ArithmeticWordCodes.word_injective h) : t = s) ▸ ht
    · exact fun h => ⟨s,h,rfl⟩

theorem selector_primrec (d a : ℕ) :
    Primrec (fun e : ℕ => thetaWord G d (EquationalParameters.specialize a e)) := by
  have compute := (SyntaxLabelRecords.fromWord_primrec bound).comp ((theta_primrec G d).comp
    (EquationalParameters.specialize_primrec.comp (Primrec.const a) Primrec.id))
  exact compute.of_eq fun e => congrArg (SyntaxLabelRecords.fromPolynomialWord bound)
    (instance_word G d (EquationalParameters.specialize a e)).1

private theorem consistent_fiber {W : Set Sentence} {e : ℕ}
    (hA : PourElPresentation.axioms (gamma G e) = PAAxioms ∪ W)
    (b : Sentence) (hb : b ∈ PAAxioms) (hc : PourElPresentation.Consistent (PAAxioms ∪ W) [b.val]) :
    Entailment.Consistent (ArithmeticNamedProofConnectives.system (gamma G e)) := by
  apply (NamedGammaModel.consistent_iff_no_falsity _).mpr
  intro absurd
  let t : Sentence := ⟨ArithmeticNamedTranslation.truth, rfl⟩
  have derivation {φ : NamedArithmeticSignature.Formula}
      (h : SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound (gamma G e) φ) :
      Derives (PAAxioms ∪ W) [b.val] φ := by
    apply (derives_iff PAAxioms W b hb φ).mpr
    rw [← hA,hilbert_iff]
    exact h
  exact hc t ⟨derivation (.reflexivity NamedArithmeticSignature.zero),derivation absurd⟩

/-- The chosen selector's own output is independent in the positive-premise
presentation, for every index enumerating the added sentence axioms. -/
theorem independent_extension (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G)
    {P : 𝚺₁.Semisentence 2} {d a : ℕ} (selection : AssignmentFor G P d a)
    (b : Sentence) (hb : b ∈ PAAxioms) {W : Set Sentence} {e : ℕ} (he : Enumerates G W e)
    (hc : PourElPresentation.Consistent (PAAxioms ∪ W) [b.val]) :
    ∃ s : Sentence, thetaWord G d (EquationalParameters.specialize a e) = ArithmeticWordCodes.word s.val ∧
      ¬ Derives (PAAxioms ∪ W) [b.val] s.val ∧ ¬ Derives (PAAxioms ∪ W) [b.val] (.neg s.val) := by
  have hA := axiom_set G agree he
  let n := EquationalParameters.specialize a e
  let s : Sentence := ⟨instanceFormula G d n,(instance_word G d n).2⟩
  obtain ⟨hp,hn⟩ := selection.2.2 e (consistent_fiber G hA b hb hc)
  have present {φ : NamedArithmeticSignature.Formula} (hs : φ.freeVariables = [])
      (h : Derives (PAAxioms ∪ W) [b.val] φ) : ArithmeticWordCodes.word φ ∈ ArithmeticWordCodes.theoremCodes (gamma G e) := by
    have h' := (derives_iff PAAxioms W b hb φ).mp h
    rw [← hA,hilbert_iff] at h'
    exact (ArithmeticWordCodes.word_theorem_iff _ φ hs).mpr
      (SyntacticNamedHilbert.native_sentence_theorem _ _ _ _ h' hs)
  refine ⟨s,rfl,fun h => hp (present s.property h),fun h => hn ?_⟩
  change ArithmeticWordCodes.negate (ArithmeticWordCodes.word s.val) ∈ _
  rw [ArithmeticWordCodes.negate_formula]
  exact present s.property h

/-- A single total recursive function serves every set of additional sentences
and every index with that precise halting set (Pour-El, Definition 8). -/
theorem effective_extension (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) (b : Sentence) (hb : b ∈ PAAxioms) :
    ∃ f : ℕ → ℕ, Primrec f ∧ (∀ e, f e ∈ ArithmeticWordCodes.SentenceCodes) ∧
      ∀ (W : Set Sentence) (e : ℕ), Enumerates G W e →
        PourElPresentation.Consistent (PAAxioms ∪ W) [b.val] →
        ∃ s : Sentence, f e = ArithmeticWordCodes.word s.val ∧
          ¬ Derives (PAAxioms ∪ W) [b.val] s.val ∧ ¬ Derives (PAAxioms ∪ W) [b.val] (.neg s.val) := by
  obtain ⟨d,a,_,selection⟩ := exists_assignment G agree
  exact ⟨_,selector_primrec G d a,
    fun e => (ArithmeticWordCodes.word_mem_sentenceCodes _).mpr (instance_word G d _).2,
    fun _ _ he hc => independent_extension G agree selection b hb he hc⟩

end EffectiveExtension

end CategoricalEssentialIncompleteness.V46.ArithmeticWordSelector
