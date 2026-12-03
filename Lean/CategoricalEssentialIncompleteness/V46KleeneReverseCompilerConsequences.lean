/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneDeductionCompilerPA
public import CategoricalEssentialIncompleteness.V46KleeneNativeSignedSearch

/-! # The signed search from a reverse translation of program indices

Section 8.3 uses one program before any theory index is given. Translating
the history programs for the diagonal and the signed search into the source
numbering selects these two indices for the actual source formula.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.ReverseTranslation
open KleeneComputation DiagonalProofBounds SignedSearch KleeneIndexedTheories.NativeSignedSearch

local notation "G" => computationGraph
local notation "H" => UniformTrace.graph
local notation "F" => historyIndexGraph G
local notation "P" => translatedProvability F

/-- The output index is the first coordinate of the translation graph. -/
def reverseLaws (R : 𝚺₁.Semisentence 2) : ArithmeticSentence :=
  “(∀ i, ∃! j, !R.val j i) ∧ ∀ i j x y, !R.val j i → (!(G).val j x y ↔ !(H).val i x y)”

def parameterFormula (R I : 𝚺₁.Semisentence 2) (S : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 3 :=
  .mkSigma “j e a. ∃ i k, !I.val i e ∧ !S.val k i a ∧ !R.val j k”

def parameterGraph (R : 𝚺₁.Semisentence 2) : 𝚺₁.Semisentence 3 :=
  parameterFormula R F CertificateParameters.specializationGraph

def specialize (r : ℕ → ℕ) (e a : ℕ) : ℕ :=
  r (CertificateParameters.specialize (historyIndex G e) a)

theorem specialize_primrec {r : ℕ → ℕ} (hr : Primrec r) : Primrec₂ (specialize r) :=
  (hr.comp (CertificateParameters.specialize_primrec.comp
    ((historyIndex_primrec G).comp Primrec.fst) Primrec.snd)).to₂

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem forward_at (e x y : M) :
    (H).val.Evalb ![historyIndex G e,x,y] ↔ (G).val.Evalb ![e,x,y] := by
  have h := consequence_iff.mp (Theory.Proof.sound output_compilation_PA) M inferInstance
  have h' : (∀ e : M, ∃! i : M, (F).val.Evalb ![i,e]) ∧
      ∀ e i x y : M, (F).val.Evalb ![i,e] → ((H).val.Evalb ![i,x,y] ↔ (G).val.Evalb ![e,x,y]) := by
    simpa [models_iff,compilationSentence] using h
  exact h'.2 e _ x y ((historyIndexGraph_eval G _ _).mpr rfl)

theorem reverse_at (R : 𝚺₁.Semisentence 2) (hR : 𝗣𝗔 ⊢ reverseLaws R) :
    (∀ i : M, ∃! j : M, R.val.Evalb ![j,i]) ∧
      ∀ i j x y : M, R.val.Evalb ![j,i] → ((G).val.Evalb ![j,x,y] ↔ (H).val.Evalb ![i,x,y]) := by
  have h := consequence_iff.mp (Theory.Proof.sound hR) M inferInstance
  simpa [models_iff,reverseLaws] using h

theorem numeral_pair (R : 𝚺₁.Semisentence 2) {j i : ℕ} (h : R.val.Evalb ![j,i]) :
    R.val.Evalb ![(j:M),(i:M)] := by
  have hr := bold_sigma_one_completeness' (M:=M) R.sigma_prop h
  rw [numeral_eq_natCast] at hr
  have hv : Nat.cast ∘ (![j,i] : Fin 2 → ℕ) = ![(j:M),(i:M)] := by
    funext k
    fin_cases k <;> rfl
  exact hv ▸ hr

private theorem parameterFormula_eval (R I : 𝚺₁.Semisentence 2) (S : 𝚺₁.Semisentence 3)
    (hi : ∀ i e : M, I.val.Evalb ![i,e] ↔ i=historyIndex G e)
    (hs : ∀ k i a : M, S.val.Evalb ![k,i,a] ↔ k=CertificateParameters.specialize i a) (j e a : M) :
    (parameterFormula R I S).val.Evalb ![j,e,a] ↔
      R.val.Evalb ![j,CertificateParameters.specialize (historyIndex G e) a] := by
  simp [parameterFormula,hi,hs]

theorem parameter_eval (R : 𝚺₁.Semisentence 2) (j e a : M) : (parameterGraph R).val.Evalb ![j,e,a] ↔
    R.val.Evalb ![j,CertificateParameters.specialize (historyIndex G e) a] :=
  parameterFormula_eval _ _ _ (historyIndexGraph_eval G) CertificateParameters.specializationGraph_eval j e a

theorem parameter_section (R : 𝚺₁.Semisentence 2) (hR : 𝗣𝗔 ⊢ reverseLaws R) {j e a : M}
    (hj : (parameterGraph R).val.Evalb ![j,e,a]) (x y : M) :
    (G).val.Evalb ![j,x,y] ↔ (G).val.Evalb ![e,ExponentialPairing.code a x,y] :=
  ((reverse_at R hR).2 _ _ x y ((parameter_eval R j e a).mp hj)).trans
    ((CertificateParameters.specialize_eval _ a x y).trans (forward_at e _ y))

end Models

theorem parameter_PA (R : 𝚺₁.Semisentence 2) (hR : 𝗣𝗔 ⊢ reverseLaws R) :
    𝗣𝗔 ⊢ KleeneComputation.parameterSentence G ExponentialPairing.graph (parameterGraph R) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have total (e a : M) : ∃ j : M, (parameterGraph R).val.Evalb ![j,e,a] := by
    obtain ⟨j,hj,_⟩ := (reverse_at (M:=M) R hR).1 (CertificateParameters.specialize (historyIndex G e) a)
    exact ⟨j,(parameter_eval R j e a).mpr hj⟩
  have law (e a j p x y : M) (hj : (parameterGraph R).val.Evalb ![j,e,a])
      (hp : ExponentialPairing.graph.val.Evalb ![p,a,x]) :
      (G).val.Evalb ![j,x,y] ↔ (G).val.Evalb ![e,p,y] := by
    obtain rfl := (ExponentialPairing.graph_eval p a x).mp hp
    exact parameter_section R hR hj x y
  simpa [models_iff,KleeneComputation.parameterSentence] using And.intro total law

theorem realizes (R : 𝚺₁.Semisentence 2) (hR : 𝗣𝗔 ⊢ reverseLaws R) (r : ℕ → ℕ)
    (hn : ∀ i : ℕ, R.val.Evalb ![r i,i]) (B : Graph) (hb : 𝗣𝗔 ⊢ functionalSentence B) :
    𝗣𝗔 ⊢ uniformSentence (programSection G (r (SyntacticSearch.searchIndex B))) B := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,uniformSentence_eval]
  intro x y
  have h := (reverse_at (M:=M) R hR).2 _ _ x y (numeral_pair R (hn (SyntacticSearch.searchIndex B)))
  simpa [programSection,numeral_eq_natCast_app] using h.trans (CertificateParameters.search_graph B hb x y)

private theorem functional_of_models (B : 𝚺₁.Semisentence 3)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e x y z : M),
      B.val.Evalb ![e,x,y] → B.val.Evalb ![e,x,z] → y=z) : 𝗣𝗔 ⊢ functionalFamilySentence B := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simpa [models_iff,functionalFamilySentence] using h M

private theorem diagonal_of_realization (B : 𝚺₁.Semisentence 3) (d : ℕ)
    (h : 𝗣𝗔 ⊢ uniformSentence (programSection B d) (diagonalGraph B)) : 𝗣𝗔 ⊢ diagonalSentence B d := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have hm := consequence_iff.mp (Theory.Proof.sound h) M inferInstance
  simpa [models_iff,uniformSentence,programSection,diagonalGraph,diagonalSentence] using hm

private theorem assignment_of_programs (B : 𝚺₁.Semisentence 3) (I : 𝚺₁.Semisentence 2)
    (index pick : ℕ → ℕ) (sectionIndex : ℕ → ℕ → ℕ)
    (hf : 𝗣𝗔 ⊢ functionalFamilySentence B)
    (hI : ∀ j e : ℕ, I.val.Evalb ![j,e] ↔ j=index e)
    (dom : ∀ e x : ℕ, (∃ y : ℕ, B.val.Evalb ![e,x,y]) ↔ ∃ y : ℕ, (H).val.Evalb ![index e,x,y])
    (hp : ∀ A : Graph, (𝗣𝗔 ⊢ functionalSentence A) →
      𝗣𝗔 ⊢ uniformSentence (programSection B (pick (SyntacticSearch.searchIndex A))) A)
    (hs : Primrec₂ sectionIndex)
    (section_eq : ∀ a e x y : ℕ, B.val.Evalb ![sectionIndex a e,x,y] ↔
      B.val.Evalb ![a,ExponentialPairing.code e x,y]) :
    ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence B d) ∧ searchLaws B d (translatedProvability I) a ∧
      IndependentSentenceAssignment B d (sectionIndex a) := by
  let d := pick (SyntacticSearch.searchIndex (diagonalGraph B))
  have hd := diagonal_of_realization B d (hp _ (diagonalGraph_functional B hf))
  let A := searchGraph B d (translatedProvability I)
  let a := pick (SyntacticSearch.searchIndex A)
  have ha := laws_of_realization B d (translatedProvability I) a
    (hp A (searchGraph_functional B d (translatedProvability I)))
  exact ⟨d,a,hd,ha,translated_signed_search B d hf hd I index hI dom a ha sectionIndex hs (section_eq a)⟩

theorem assignment (R : 𝚺₁.Semisentence 2) (hR : 𝗣𝗔 ⊢ reverseLaws R) (r : ℕ → ℕ)
    (hr : Primrec r) (hn : ∀ i : ℕ, R.val.Evalb ![r i,i]) :
    ∃ d a : ℕ, (𝗣𝗔 ⊢ diagonalSentence G d) ∧ searchLaws G d P a ∧
      IndependentSentenceAssignment G d (specialize r a) :=
  assignment_of_programs G F (historyIndex G) r (specialize r)
    (functional_of_models G fun _ _ _ _ _ _ _ => computation_functional) (historyIndexGraph_eval G)
    (fun e x => exists_congr fun y => (forward_at e x y).symm)
    (realizes R hR r hn) (specialize_primrec hr)
    (fun a e x y => parameter_section R hR ((parameter_eval R _ a e).mpr (hn _)) x y)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.ReverseTranslation
