/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneOriginalTrace
public import CategoricalEssentialIncompleteness.V46KleeneSectionSentences

/-! # Changing the pairing of traces in Section 6

If two program pairings pack different numbers for the same stage and
output, their traces agree at the corresponding codes. The proof also
constructs the diagonal for the formula written with the given pairing.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalTrace
open KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch PrintedSentenceMorphism

open CategoryTheory CategoryTheory.PCategoryStruct FailureOfComposition.TypedProgramCategory

theorem signed_at_diagonal (d : ℕ)
    (hd : SectionMorphism.numerical d = diag (omegaObject 𝗣𝗔) ≫ SectionMorphism.evaluator) :
    let a := ChosenTrace.signedSearchIndex graph d
    searchLaws graph d (ChosenTrace.provability graph) a ∧
      (∀ e : ℕ, word (interpretation.map (SectionMorphism.sentenceMorphism graph d a) (point e)) =
        theta graph d (EquationalParameters.specialize a e)) ∧
      ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system (KleeneIndexedTheories.axioms graph e)) →
        KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms graph e)
          (theta graph d (EquationalParameters.specialize a e)) :=
  SectionMorphism.signed_sentence_at_diagonal graph agreement_PA d hd

/-- One program is specialized at every standard parameter. Its value under
the total sentence morphism is the word obtained from the same diagonal. -/
theorem signed_sentences :
    ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence graph d) ∧ searchLaws graph d (ChosenTrace.provability graph) a ∧
      (∀ e : ℕ, word (interpretation.map (SectionMorphism.sentenceMorphism graph d a) (point e)) =
        theta graph d (EquationalParameters.specialize a e)) ∧
      ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system (KleeneIndexedTheories.axioms graph e)) →
        KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms graph e)
          (theta graph d (EquationalParameters.specialize a e)) := by
  obtain ⟨d,a,hd,search,independent⟩ := SectionMorphism.signed_sentences graph agreement_PA
  refine ⟨d,a,hd,search,SectionMorphism.sentence_value graph d a,?_⟩
  intro e consistent
  simpa only [SectionMorphism.sentence_value] using independent e consistent

namespace Pairing
open KleeneEquational.Arithmetic
open KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch
local notation "K" => BoundedRules.firstTest
local notation "U" => BoundedValidity.output

abbrev trace (P : 𝚺₁.Semisentence 3) :=
  KleeneComputation.traceCode K (OriginalStage.reader U) P

def family (P : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 3 :=
  let R := trace P
  .mkSigma “e x y. ∃ t, !R.val e x t ∧ ∃ h, !P.val t h y”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem paired_at (P : 𝚺₁.Semisentence 3) (e x t : M) :
    (trace P).val.Evalb ![e,x,t] ↔ (pairedTrace P).val.Evalb ![e,x,t] := by
  rw [KleeneComputation.traceCode_eval,pairedTrace_eval]
  exact exists_congr fun h => exists_congr fun y => and_congr_right fun _ =>
    OriginalStage.trace_at U OriginalTrace.reads_output e x h y

theorem at_code (P : 𝚺₁.Semisentence 3) (hp : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence P)
    (e x : M) {t h y : M} (code : P.val.Evalb ![t,h,y]) : (trace P).val.Evalb ![e,x,t] ↔
      firstAccepted e x h ∧ rawOutputGraph.val.Evalb ![h,y] := by
  have model := consequence_iff.mp (Theory.Proof.sound hp) M inferInstance
  obtain ⟨_,unique⟩ : (∀ a b : M, ∃ p : M, P.val.Evalb ![p,a,b]) ∧
      ∀ p a b a' b' : M, P.val.Evalb ![p,a,b] → P.val.Evalb ![p,a',b'] → a=a' ∧ b=b' := by
    simpa [models_iff,KleeneComputation.pairingSentence] using model
  rw [paired_at,pairedTrace_eval]
  constructor
  · rintro ⟨a,b,hab,hs⟩
    obtain ⟨rfl,rfl⟩ := unique t a b h y hab code
    exact (firstStage_eval e x _ _).mp hs
  · exact fun hs => ⟨h,y,code,(firstStage_eval e x h y).mpr hs⟩

theorem recode (P Q : 𝚺₁.Semisentence 3)
    (hp : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence P) (hq : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence Q)
    {h y p q : M} (pcode : P.val.Evalb ![p,h,y]) (qcode : Q.val.Evalb ![q,h,y]) (e x : M) :
    (trace P).val.Evalb ![e,x,p] ↔ (trace Q).val.Evalb ![e,x,q] :=
  (at_code P hp e x pcode).trans (at_code Q hq e x qcode).symm

theorem family_at (P : 𝚺₁.Semisentence 3) (hp : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence P) (e x y : M) :
    (family P).val.Evalb ![e,x,y] ↔ computationGraph.val.Evalb ![e,x,y] := by
  simpa [family,paired_at] using (graph_iff_paired_trace P hp e x y).symm

end Models

theorem agreement_PA (P : 𝚺₁.Semisentence 3) (hp : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence P) :
    𝗣𝗔 ⊢ ChosenTrace.agreement (family P) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,ChosenTrace.agreement] using family_at P hp (M:=M)

theorem exponential_PA : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence ExponentialPairing.graph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have codes (a b : M) : ∃ p : M, p=ExponentialPairing.code a b := ⟨_,rfl⟩
  have unique (p a b a' b' : M) (h : p=ExponentialPairing.code a b) (k : p=ExponentialPairing.code a' b') :=
    ExponentialPairing.code_injective (h.symm.trans k)
  simpa [models_iff,KleeneComputation.pairingSentence] using And.intro codes unique

theorem two_pairings {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e x h y : M) :
    (trace CertificateParameters.nativePair).val.Evalb ![e,x,⟪h,y⟫] ↔
      (trace ExponentialPairing.graph).val.Evalb ![e,x,ExponentialPairing.code h y] :=
  recode _ _ CertificateParameters.nativePair_PA exponential_PA
    (by simp [CertificateParameters.nativePair]) ((ExponentialPairing.graph_eval _ _ _).mpr rfl) e x

theorem native_family : family CertificateParameters.nativePair = OriginalTrace.graph := rfl

theorem signed_word (P : 𝚺₁.Semisentence 3) (hp : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence P) :
    ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence (family P) d) ∧
      searchLaws (family P) d (ChosenTrace.provability (family P)) a ∧
      ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system (KleeneIndexedTheories.axioms (family P) e)) →
        KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms (family P) e)
          (theta (family P) d (EquationalParameters.specialize a e)) := by
  obtain ⟨d,a,hd,search,hi⟩ := SectionMorphism.signed_sentences (family P) (agreement_PA P hp)
  refine ⟨d,a,hd,search,fun e hc => ?_⟩
  simpa only [SectionMorphism.sentence_value] using hi e hc

end Pairing
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.OriginalTrace
