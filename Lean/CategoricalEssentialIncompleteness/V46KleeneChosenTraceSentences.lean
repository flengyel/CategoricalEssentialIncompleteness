/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrintedEvaluationPA
public import CategoricalEssentialIncompleteness.V46KleeneDeductionRecordApplications
public import CategoricalEssentialIncompleteness.V46KleeneIndexedConclusionSearchPA
public import CategoricalEssentialIncompleteness.V46KleenePrintedSentenceMorphism

/-! # The sentence constructed from the chosen trace formula

Replacing an evaluation formula by a provably equivalent formula can change
the Gödel number of its diagonal sentence. For the chosen formula itself we
select an index for its diagonal and a program for its two signed provability
tests. The numerical parameter operation is the twofold specialization of
Lemma 6.1.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.ChosenTrace
open KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch
open KleeneIndexedTheories.NativeSignedSearch
local notation "G" => computationGraph
local notation "P" => CertificateParameters.nativePair

/-- The output projection is written relationally using the program pairing. -/
def byTrace (A : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 3 :=
  .mkSigma “e x y. ∃ t, !A.val e x t ∧ ∃ h, !(P).val t h y”

def ordinary : 𝚺₁.Semisentence 3 := byTrace deductionTrace

def bounded : 𝚺₁.Semisentence 3 :=
  byTrace (KleeneComputation.traceCode DeductionRecord.computation DeductionRecord.outputGraph P)

def agreement (B : 𝚺₁.Semisentence 3) : ArithmeticSentence :=
  “∀ e x y, !B.val e x y ↔ !(G).val e x y”

def provability (B : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 2 :=
  IndexedConclusion.imageFormula ExponentialPairing.graph B IndexedConclusion.conclusionIndex

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem agreement_at (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B) (e x y : M) :
    B.val.Evalb ![e,x,y] ↔ (G).val.Evalb ![e,x,y] := by
  have h := consequence_iff.mp (Theory.Proof.sound hb) M inferInstance
  have he : ∀ i u v : M, B.val.Evalb ![i,u,v] ↔ (G).val.Evalb ![i,u,v] := by
    simpa [models_iff,agreement] using h
  exact he e x y

theorem same_proofs (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B) (e z : M) :
    (provability B).val.Evalb ![e,z] ↔ IndexedConclusion.provability.val.Evalb ![e,z] := by
  simp [provability,IndexedConclusion.provability,IndexedConclusion.imageFormula,agreement_at B hb,
    numeral_eq_natCast_app]

theorem ordinary_at (e x y : M) : ordinary.val.Evalb ![e,x,y] ↔ (G).val.Evalb ![e,x,y] := by
  simpa [ordinary,byTrace,deductionTrace] using
    (graph_iff_paired_trace P CertificateParameters.nativePair_PA e x y).symm

theorem bounded_at (e x y : M) : bounded.val.Evalb ![e,x,y] ↔ (G).val.Evalb ![e,x,y] := by
  have h := consequence_iff.mp (Theory.Proof.sound (KleeneComputation.traceCodeGraph_PA
    DeductionRecord.computation DeductionRecord.outputGraph P CertificateParameters.nativePair_PA)) M inferInstance
  have he : ∀ i u v : M, DeductionRecord.graph.val.Evalb ![i,u,v] ↔ bounded.val.Evalb ![i,u,v] := by
    simpa [models_iff,KleeneComputation.traceCodeGraphSentence,bounded,byTrace] using h
  exact (he e x y).symm.trans (DeductionRecord.graph_iff e x y)

end Models

theorem ordinary_PA : 𝗣𝗔 ⊢ agreement ordinary := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,agreement] using ordinary_at (M:=M)

theorem bounded_PA : 𝗣𝗔 ⊢ agreement bounded := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,agreement] using bounded_at (M:=M)

theorem evaluation_PA (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B) :
    𝗣𝗔 ⊢ TranslatedEvaluation.evaluationLaws ExponentialPairing.graph B
      EquationalParameters.specializationGraph PrintedEvaluation.compositionGraph PrintedEvaluation.universalIndex := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h := consequence_iff.mp (Theory.Proof.sound PrintedEvaluation.evaluation_PA) M inferInstance
  simpa [models_iff,TranslatedEvaluation.evaluationLaws,agreement_at B hb] using h

theorem fixed_section_PA (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B) (e : ℕ) :
    𝗣𝗔 ⊢ TranslatedEvaluation.fixedSectionLaws B EquationalParameters.specializationGraph
      (PrintedEvaluation.sectionIndex e) e := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h := consequence_iff.mp (Theory.Proof.sound (PrintedEvaluation.fixedSection_PA e)) M inferInstance
  simpa [models_iff,TranslatedEvaluation.fixedSectionLaws,agreement_at B hb] using h

theorem realization (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B)
    (A : Graph) (ha : 𝗣𝗔 ⊢ functionalSentence A) :
    𝗣𝗔 ⊢ uniformSentence (KleeneComputation.programSection B (EquationalParameters.program A)) A := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,uniformSentence_eval]
  intro x y
  simpa [KleeneComputation.programSection,numeral_eq_natCast_app] using
    (agreement_at B hb (EquationalParameters.program A:M) x y).trans (EquationalParameters.program_eval A ha x y)

private theorem functional_PA (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B) :
    𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence B := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h (e x y z : M) (hy : B.val.Evalb ![e,x,y]) (hz : B.val.Evalb ![e,x,z]) : y=z :=
    computation_functional ((agreement_at B hb e x y).mp hy) ((agreement_at B hb e x z).mp hz)
  simpa [models_iff,KleeneComputation.functionalFamilySentence] using h

def signedSearchIndex (B : 𝚺₁.Semisentence 3) (d : ℕ) : ℕ :=
  EquationalParameters.program (searchGraph B d (provability B))

theorem assignment_at_diagonal (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B)
    (d : ℕ) (hd : 𝗣𝗔 ⊢ diagonalSentence B d) :
    searchLaws B d (provability B) (signedSearchIndex B d) ∧
      IndependentSentenceAssignment B d (EquationalParameters.specialize (M:=ℕ) (signedSearchIndex B d)) := by
  let a := signedSearchIndex B d
  have ha : searchLaws B d (provability B) a := laws_of_realization B d (provability B) a
    (realization B hb _ (searchGraph_functional B d (provability B)))
  have hP : proofFibers (provability B) (fun e => ArithmeticUniformIndependent.gamma (historyIndex G e)) :=
    fun e z => (same_proofs B hb e z).trans (IndexedConclusion.proof_fibers e z)
  refine ⟨ha,sentence_morphism B d _ (EquationalParameters.specialize_primrec.comp
    (Primrec.const a) Primrec.id) ?_⟩
  intro e hc
  have hax := @KleeneIndexedTheories.axioms_agree B e (historyIndex G e)
    (fun z => exists_congr fun y => (agreement_at B hb e z y).trans (ReverseTranslation.forward_at e z y).symm)
  have h := independent_instance B d (provability B) (functional_PA B hb) hd a ha
    (fun i => ArithmeticUniformIndependent.gamma (historyIndex G i)) hP e (EquationalParameters.specialize a e)
    (ArithmeticIndexedPAEnumeration.fiber_extendsPA (historyIndex G e)) ((KleeneIndexedTheories.consistent_iff hax).mp hc)
    (fun x y => (agreement_at B hb _ x y).trans
      ((EquationalParameters.specialize_eval a e x y).trans (agreement_at B hb a _ y).symm))
  exact ⟨fun hp => h.1 ((KleeneIndexedTheories.derives_iff hax _).mp hp),
    fun hn => h.2 ((KleeneIndexedTheories.derives_iff hax _).mp hn)⟩

theorem independent_assignment (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B) :
    ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence B d) ∧ searchLaws B d (provability B) a ∧
      IndependentSentenceAssignment B d (EquationalParameters.specialize (M:=ℕ) a) := by
  let d := EquationalParameters.program (diagonalGraph B)
  have hd : 𝗣𝗔 ⊢ diagonalSentence B d := by
    have h := realization B hb (diagonalGraph B) (diagonalGraph_functional B (functional_PA B hb))
    apply complete.{0} 𝗣𝗔
    intro M _ _
    have he := consequence_iff.mp (Theory.Proof.sound h) M inferInstance
    simpa [models_iff,uniformSentence_eval,diagonalGraph,diagonalSentence,KleeneComputation.programSection,
      numeral_eq_natCast_app,d] using he
  exact ⟨d,signedSearchIndex B d,hd,assignment_at_diagonal B hb d hd⟩

open CategoryTheory PrintedSentenceMorphism

/-- The diagonal formula, proof image and numerical instance all use the chosen
trace formula. The morphism belongs to the total category of the splitting. -/
theorem split_assignment (B : 𝚺₁.Semisentence 3) (hb : 𝗣𝗔 ⊢ agreement B) :
    ∃ (d a : ℕ) (q : parameter ⟶ sentence), (𝗣𝗔 ⊢ diagonalSentence B d) ∧ searchLaws B d (provability B) a ∧
      (∀ e : ℕ, word (interpretation.map q (point e))=theta B d (EquationalParameters.specialize a e)) ∧
      ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system (KleeneIndexedTheories.axioms B e)) →
        KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms B e)
          (word (interpretation.map q (point e))) := by
  obtain ⟨d,a,hd,ha,H⟩ := independent_assignment B hb
  obtain ⟨q,hq,hi⟩ := of_assignment B d _ H
  exact ⟨d,a,q,hd,ha,hq,hi⟩

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.ChosenTrace
