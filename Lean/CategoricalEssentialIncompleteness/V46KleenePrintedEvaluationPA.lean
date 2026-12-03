/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneProgramPairParameterPA
public import CategoricalEssentialIncompleteness.V46KleeneTranslatedEvaluationPA

/-! # The universal, composition and fixed-section programs of Lemma 6.1

The universal program recodes its exponential input for the native interpreter.
The composition program searches pairs of original deduction traces. Its index
and the indices for the fixed sections use the same two-step parameter function.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.PrintedEvaluation
open EquationalParameters
local notation "G" => computationGraph
local notation "S" => EquationalParameters.specializationGraph

def interpreter : ℕ := program (pairedInput G)

def recodeFormula (P B : 𝚺₁.Semisentence 3) (d : ℕ) : Graph :=
  .mkSigma “p y. ∃ e x n, !P.val p e x ∧ !pairDef.val n e x ∧ !B.val !!d n y”

def recoding := recodeFormula ExponentialPairing.graph G interpreter
def universalIndex : ℕ := program recoding
def compositionIndex : ℕ := program TranslatedEvaluation.compositionSearch

def compositionGraph := TranslatedEvaluation.compositionApplication ExponentialPairing.graph S compositionIndex

def sectionFormula (N : 𝚺₁.Semisentence 3) (e : ℕ) : Graph :=
  .mkSigma “a p. !N.val p !!e a”

def sectionIndex (e : ℕ) : ℕ := program (sectionFormula S e)

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def compose (f e : M) : M := specialize (compositionIndex:M) (ExponentialPairing.code f e)

theorem paired_at (e x y : M) : (pairedInput G).val.Evalb ![⟪e,x⟫,y] ↔ (G).val.Evalb ![e,x,y] := by
  simp [pairedInput]

theorem recoding_at (e x y : M) : recoding.val.Evalb ![ExponentialPairing.code e x,y] ↔
    (G).val.Evalb ![(interpreter:M),⟪e,x⟫,y] := by
  have h : recoding.val.Evalb ![ExponentialPairing.code e x,y] ↔ ∃ a b : M,
      ExponentialPairing.code e x=ExponentialPairing.code a b ∧ (G).val.Evalb ![(interpreter:M),⟪a,b⟫,y] := by
    simp [recoding,recodeFormula,numeral_eq_natCast_app]
  rw [h]
  constructor
  · rintro ⟨a,b,hp,hg⟩
    obtain ⟨rfl,rfl⟩ := ExponentialPairing.code_injective hp
    exact hg
  · exact fun hg => ⟨e,x,rfl,hg⟩

theorem compositionGraph_eval (j f e : M) : compositionGraph.val.Evalb ![j,f,e] ↔ j=compose f e := by
  simp [compositionGraph,TranslatedEvaluation.compositionApplication,specializationGraph_eval,compose,numeral_eq_natCast_app]

theorem sectionFormula_eval (e : ℕ) (a p : M) : (sectionFormula S e).val.Evalb ![a,p] ↔ p=specialize (e:M) a := by
  simp [sectionFormula,specializationGraph_eval,numeral_eq_natCast_app]

end Models

theorem paired_functional : 𝗣𝗔 ⊢ functionalSentence (pairedInput G) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro p y z hy hz
  obtain ⟨e,x,rfl⟩ : ∃ e x : M, p=⟪e,x⟫ := ⟨_,_,(pair_unpair p).symm⟩
  exact computation_functional ((paired_at e x y).mp hy) ((paired_at e x z).mp hz)

theorem recoding_functional : 𝗣𝗔 ⊢ functionalSentence recoding := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro p y z hy hz
  obtain ⟨e,x,rfl⟩ := ExponentialPairing.code_surjective p
  exact computation_functional ((recoding_at e x y).mp hy) ((recoding_at e x z).mp hz)

theorem sectionFormula_functional (e : ℕ) : 𝗣𝗔 ⊢ functionalSentence (sectionFormula S e) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro a p q hp hq
  exact ((sectionFormula_eval e a p).mp hp).trans ((sectionFormula_eval e a q).mp hq).symm

theorem compose_primrec : Primrec₂ (compose (M:=ℕ)) :=
  specialize_primrec.comp (Primrec.const _) ExponentialPairing.code_primrec

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem interpreter_eval (e x y : M) : (G).val.Evalb ![(interpreter:M),⟪e,x⟫,y] ↔ (G).val.Evalb ![e,x,y] :=
  (program_eval _ paired_functional _ y).trans (paired_at e x y)

theorem recoding_eval (e x y : M) : (G).val.Evalb ![(universalIndex:M),ExponentialPairing.code e x,y] ↔
    (G).val.Evalb ![(interpreter:M),⟪e,x⟫,y] :=
  (program_eval _ recoding_functional _ y).trans (recoding_at e x y)

theorem universal_eval (e x y : M) : (G).val.Evalb ![(universalIndex:M),ExponentialPairing.code e x,y] ↔
    (G).val.Evalb ![e,x,y] := (recoding_eval e x y).trans (interpreter_eval e x y)

theorem composition_eval (f e x z : M) : (G).val.Evalb ![compose f e,x,z] ↔
    ∃ y : M, (G).val.Evalb ![e,x,y] ∧ (G).val.Evalb ![f,y,z] :=
  (specialize_eval (compositionIndex:M) (ExponentialPairing.code f e) x z).trans
    ((program_eval _ TranslatedEvaluation.composition_functional _ z).trans (TranslatedEvaluation.composition_at f e x z))

theorem fixedSection_eval (e : ℕ) (a p : M) : (G).val.Evalb ![(sectionIndex e:M),a,p] ↔ p=specialize (e:M) a :=
  (program_eval _ (sectionFormula_functional e) a p).trans (sectionFormula_eval e a p)

end Models

def interpreterLaws (B P N : 𝚺₁.Semisentence 3) (d u v : ℕ) : ArithmeticSentence :=
  “(∀ e x n y, !N.val n e x → (!B.val !!d n y ↔ !B.val e x y)) ∧
    (∀ e x p n y, !P.val p e x → !N.val n e x → (!B.val !!u p y ↔ !B.val !!d n y)) ∧
    ∀ e a x q n p y, !N.val q a x → !N.val n e q → !P.val p a x → (!B.val !!v n y ↔ !B.val e p y)”

theorem interpreter_PA : 𝗣𝗔 ⊢ interpreterLaws G ExponentialPairing.graph CertificateParameters.nativePair
    interpreter universalIndex adapterIndex := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h₁ (e x n y : M) (hn : n=⟪e,x⟫) : (G).val.Evalb ![(interpreter:M),n,y] ↔ (G).val.Evalb ![e,x,y] := by
    subst n
    exact interpreter_eval e x y
  have h₂ (e x p n y : M) (hp : p=ExponentialPairing.code e x) (hn : n=⟪e,x⟫) :
      (G).val.Evalb ![(universalIndex:M),p,y] ↔ (G).val.Evalb ![(interpreter:M),n,y] := by
    subst p n
    exact recoding_eval e x y
  have h₃ (e a x q n p y : M) (hq : q=⟪a,x⟫) (hn : n=⟪e,q⟫) (hp : p=ExponentialPairing.code a x) :
      (G).val.Evalb ![(adapterIndex:M),n,y] ↔ (G).val.Evalb ![e,p,y] := by
    subst q n p
    exact adapter_eval e a x y
  simpa [models_iff,interpreterLaws,CertificateParameters.nativePair,numeral_eq_natCast_app] using And.intro h₁ (And.intro h₂ h₃)

theorem evaluation_PA : 𝗣𝗔 ⊢ TranslatedEvaluation.evaluationLaws ExponentialPairing.graph G S compositionGraph
    universalIndex := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have hf (e x y z : M) (hy : (G).val.Evalb ![e,x,y]) (hz : (G).val.Evalb ![e,x,z]) := computation_functional hy hz
  have hu (e x p y : M) (hp : p=ExponentialPairing.code e x) :
      (G).val.Evalb ![(universalIndex:M),p,y] ↔ (G).val.Evalb ![e,x,y] := hp.symm ▸ universal_eval e x y
  have stotal (e a : M) : ∃! j : M, j=specialize e a := ⟨_,rfl,fun _ h => h⟩
  have hs (e a j p x y : M) (hj : j=specialize e a) (hp : p=ExponentialPairing.code a x) :
      (G).val.Evalb ![j,x,y] ↔ (G).val.Evalb ![e,p,y] := by
    subst j p
    exact specialize_eval e a x y
  have ctotal (f e : M) : ∃! j : M, j=compose f e := ⟨_,rfl,fun _ h => h⟩
  have hc (f e j x z : M) (hj : j=compose f e) : (G).val.Evalb ![j,x,z] ↔
      ∃ y : M, (G).val.Evalb ![e,x,y] ∧ (G).val.Evalb ![f,y,z] := by
    subst j
    exact composition_eval f e x z
  simpa [models_iff,TranslatedEvaluation.evaluationLaws,specializationGraph_eval,compositionGraph_eval,numeral_eq_natCast_app] using
    And.intro hf (And.intro hu (And.intro stotal (And.intro hs (And.intro ctotal hc))))

theorem fixedSection_PA (e : ℕ) : 𝗣𝗔 ⊢ TranslatedEvaluation.fixedSectionLaws G S (sectionIndex e) e := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h := fixedSection_eval (M:=M) e
  have total (a : M) : ∃! p : M, (G).val.Evalb ![(sectionIndex e:M),a,p] :=
    ⟨_,(h a _).mpr rfl,fun p hp => (h a p).mp hp⟩
  simpa [models_iff,TranslatedEvaluation.fixedSectionLaws,specializationGraph_eval,numeral_eq_natCast_app] using And.intro h total

open KleeneComputation KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch
open KleeneIndexedTheories.NativeSignedSearch

/-- The specialization in Section 8.3 uses the same two native parameter
applications as the parameter equation in Lemma 6.1. -/
theorem signed_assignment : ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence G d) ∧
    searchLaws G d (translatedProvability (historyIndexGraph G)) a ∧
    IndependentSentenceAssignment G d (specialize (M:=ℕ) a) := by
  obtain ⟨d,a,hd,ha,_⟩ := HistoryChecker.native_assignment
  have hf : 𝗣𝗔 ⊢ functionalFamilySentence G := by
    apply complete.{0} 𝗣𝗔
    intro M _ _
    simpa [models_iff,functionalFamilySentence] using
      (fun (e x y z : M) (hy : (G).val.Evalb ![e,x,y]) (hz : (G).val.Evalb ![e,x,z]) => computation_functional hy hz)
  exact ⟨d,a,hd,ha,translated_signed_search G d hf hd (historyIndexGraph G) (historyIndex G)
    (historyIndexGraph_eval G) (fun e x => exists_congr fun y => (forward_at e x y).symm) a ha
    (specialize (M:=ℕ)) specialize_primrec (fun e x y => specialize_eval a e x y)⟩

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.PrintedEvaluation
