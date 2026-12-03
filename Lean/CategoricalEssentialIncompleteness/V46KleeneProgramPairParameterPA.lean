/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneHistoryCheckerSoundness

/-! # Program pairing and the two parameter applications in Lemma 6.1

The native parameter fixes the first coordinate of the evaluator's pairing.
The adapter reads a right-nested program pair and uses the exponential pairing
for the input of the indicated program.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.EquationalParameters
open KleeneComputation HistoryChecker

local notation "G" => computationGraph
local notation "H" => UniformTrace.graph

def program (B : Graph) : ℕ := translate (SyntacticSearch.searchIndex B)

def nativeGraph := ReverseTranslation.parameterFormula translationGraph (historyIndexGraph G)
  CertificateParameters.nativeGraph

def adapterFormula (P B : 𝚺₁.Semisentence 3) : Graph :=
  .mkSigma “p y. ∃ e q a x z, !pairDef.val p e q ∧ !pairDef.val q a x ∧ !P.val z a x ∧ !B.val e z y”

def adapter := adapterFormula ExponentialPairing.graph G
def adapterIndex : ℕ := program adapter

def twice (N : 𝚺₁.Semisentence 3) (v : ℕ) : 𝚺₁.Semisentence 3 :=
  .mkSigma “j e a. ∃ d, !N.val d !!v e ∧ !N.val j d a”

def specializationGraph := twice nativeGraph adapterIndex

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def reverseIndex (i : M) : M :=
  RightWitness.adapterSystem (baseProgram:M) (RightWitness.standard 0 1 rootLetter) (functionLetter 2:M) i

theorem translationGraph_eval (j i : M) : translationGraph.val.Evalb ![j,i] ↔ j=reverseIndex i :=
  RightWitness.adapterIndexGraph_eval _ _ _ _ _ j i

theorem reverse_at (i x y : M) : (G).val.Evalb ![reverseIndex i,x,y] ↔ (H).val.Evalb ![i,x,y] := by
  have h := consequence_iff.mp (Theory.Proof.sound reverse_translation_PA) M inferInstance
  have hh : (∀ i : M, ∃! j : M, translationGraph.val.Evalb ![j,i]) ∧
      ∀ i j x y : M, translationGraph.val.Evalb ![j,i] → ((G).val.Evalb ![j,x,y] ↔ (H).val.Evalb ![i,x,y]) := by
    simpa [models_iff,ReverseTranslation.reverseLaws] using h
  exact hh.2 i _ x y ((translationGraph_eval _ _).mpr rfl)

theorem forward_at (e x y : M) : (H).val.Evalb ![historyIndex G e,x,y] ↔ (G).val.Evalb ![e,x,y] := by
  let F := historyIndexGraph G
  have h := consequence_iff.mp (Theory.Proof.sound output_compilation_PA) M inferInstance
  have hh : (∀ e : M, ∃! i : M, F.val.Evalb ![i,e]) ∧
      ∀ e i x y : M, F.val.Evalb ![i,e] → ((H).val.Evalb ![i,x,y] ↔ (G).val.Evalb ![e,x,y]) := by
    simpa [models_iff,compilationSentence,F] using h
  exact hh.2 e _ x y ((historyIndexGraph_eval G _ _).mpr rfl)

theorem program_eval (B : Graph) (hB : 𝗣𝗔 ⊢ functionalSentence B) (x y : M) :
    (G).val.Evalb ![(program B:M),x,y] ↔ B.val.Evalb ![x,y] := by
  have h := ReverseTranslation.realizes translationGraph reverse_translation_PA translate translation_numeral B hB
  have hm := consequence_iff.mp (Theory.Proof.sound h) M inferInstance
  rw [models_iff,uniformSentence_eval] at hm
  simpa [program,programSection,numeral_eq_natCast_app] using hm x y

def nativeParameter (d a : M) : M := reverseIndex (CertificateParameters.nativeParameter (historyIndex G d) a)

def specialize (e a : M) : M := nativeParameter (nativeParameter (adapterIndex:M) e) a

private theorem parameterFormula_eval (R I : 𝚺₁.Semisentence 2) (S : 𝚺₁.Semisentence 3)
    (hr : ∀ j i : M, R.val.Evalb ![j,i] ↔ j=reverseIndex i)
    (hi : ∀ k e : M, I.val.Evalb ![k,e] ↔ k=historyIndex G e)
    (hs : ∀ k d a : M, S.val.Evalb ![k,d,a] ↔ k=CertificateParameters.nativeParameter d a) (j d a : M) :
    (ReverseTranslation.parameterFormula R I S).val.Evalb ![j,d,a] ↔ j=nativeParameter d a := by
  simp [ReverseTranslation.parameterFormula,hr,hi,hs,nativeParameter]

theorem nativeGraph_eval (j d a : M) : nativeGraph.val.Evalb ![j,d,a] ↔ j=nativeParameter d a :=
  parameterFormula_eval _ _ _ translationGraph_eval (historyIndexGraph_eval G) CertificateParameters.nativeGraph_eval j d a

theorem native_eval (d a x y : M) :
    (G).val.Evalb ![nativeParameter d a,x,y] ↔ (G).val.Evalb ![d,⟪a,x⟫,y] :=
  (reverse_at _ x y).trans ((CertificateParameters.native_eval (historyIndex G d) a x y).trans (forward_at d _ y))

theorem adapter_at (e a x y : M) : adapter.val.Evalb ![⟪e,⟪a,x⟫⟫,y] ↔
    (G).val.Evalb ![e,ExponentialPairing.code a x,y] := by
  simp [adapter,adapterFormula]

private theorem twice_eval (N : 𝚺₁.Semisentence 3) (v : ℕ)
    (hN : ∀ j d a : M, N.val.Evalb ![j,d,a] ↔ j=nativeParameter d a) (j e a : M) :
    (twice N v).val.Evalb ![j,e,a] ↔ j=nativeParameter (nativeParameter (v:M) e) a := by
  simp [twice,hN,numeral_eq_natCast_app]

theorem specializationGraph_eval (j e a : M) : specializationGraph.val.Evalb ![j,e,a] ↔ j=specialize e a :=
  twice_eval _ _ nativeGraph_eval j e a

end Models

theorem reverseIndex_nat (i : ℕ) : reverseIndex i=translate i :=
  ((translationGraph_eval _ _).mp (translation_numeral i)).symm

theorem reverseIndex_primrec : Primrec (reverseIndex (M:=ℕ)) :=
  translation_primrec.of_eq fun i => (reverseIndex_nat i).symm

theorem native_primrec : Primrec₂ (nativeParameter (M:=ℕ)) := by
  have h : Primrec (fun p : ℕ × ℕ => CertificateParameters.nativeParameter (historyIndex G p.1) p.2) :=
    CertificateParameters.native_primrec.comp ((historyIndex_primrec G).comp Primrec.fst) Primrec.snd
  exact (reverseIndex_primrec.comp h).to₂

theorem specialize_primrec : Primrec₂ (specialize (M:=ℕ)) := by
  have h : Primrec (fun p : ℕ × ℕ => nativeParameter (nativeParameter adapterIndex p.1) p.2) :=
    native_primrec.comp (native_primrec.comp (Primrec.const _) Primrec.fst) Primrec.snd
  exact h.of_eq fun p => by simp only [specialize,natCast_nat]

theorem adapter_functional : 𝗣𝗔 ⊢ functionalSentence adapter := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro p y z hy hz
  obtain ⟨e,q,rfl⟩ : ∃ e q : M, p=⟪e,q⟫ := ⟨_,_,(pair_unpair p).symm⟩
  obtain ⟨a,x,rfl⟩ : ∃ a x : M, q=⟪a,x⟫ := ⟨_,_,(pair_unpair q).symm⟩
  exact computation_functional ((adapter_at e a x y).mp hy) ((adapter_at e a x z).mp hz)

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem adapter_eval (e a x y : M) : (G).val.Evalb ![(adapterIndex:M),⟪e,⟪a,x⟫⟫,y] ↔
    (G).val.Evalb ![e,ExponentialPairing.code a x,y] :=
  (program_eval adapter adapter_functional _ y).trans (adapter_at _ _ _ _)

theorem specialize_eval (e a x y : M) : (G).val.Evalb ![specialize e a,x,y] ↔
    (G).val.Evalb ![e,ExponentialPairing.code a x,y] := by
  rw [specialize,native_eval,native_eval]
  exact adapter_eval e a x y

theorem specialize_natCast (e a : ℕ) : ((specialize e a : ℕ):M)=specialize (e:M) (a:M) := by
  have h := bold_sigma_one_completeness' (M:=M) specializationGraph.sigma_prop
    ((specializationGraph_eval (specialize e a) e a).mpr rfl)
  rw [numeral_eq_natCast] at h
  have hv : Nat.cast ∘ (![specialize e a,e,a] : Fin 3 → ℕ)=![((specialize e a : ℕ):M),(e:M),(a:M)] := by
    funext j
    fin_cases j <;> rfl
  exact (specializationGraph_eval _ _ _).mp (hv ▸ h)

end Models

theorem parameter_PA : 𝗣𝗔 ⊢ parameterSentence G CertificateParameters.nativePair nativeGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff,parameterSentence,CertificateParameters.nativePair,nativeGraph_eval]
  rintro d a _ _ x y rfl rfl
  exact native_eval d a x y

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.EquationalParameters
