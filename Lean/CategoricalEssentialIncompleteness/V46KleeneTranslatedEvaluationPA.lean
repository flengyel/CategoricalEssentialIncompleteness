/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneSourceTraceComposition
public import CategoricalEssentialIncompleteness.V46KleeneReverseCompilerConsequences

/-! # Evaluation indices for the equational numbering in Lemma 6.1

Translate the search programs for the universal graph, the first successful
pair of traces, and the graph of a fixed parameter function. The universal
and composition programs take inputs in the manuscript's exponential pairing.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.TranslatedEvaluation
open KleeneComputation ReverseTranslation

local notation "G" => computationGraph

def universalFormula (P B : 𝚺₁.Semisentence 3) : Graph :=
  .mkSigma “p y. ∃ e x, !P.val p e x ∧ !B.val e x y”

def universalSearch := universalFormula ExponentialPairing.graph G

def compositionFormula (P : 𝚺₁.Semisentence 3) (B : 𝚺₁.Semisentence 4) : Graph :=
  .mkSigma “p z. ∃ v x f e, !P.val p v x ∧ !P.val v f e ∧ !B.val f e x z”

def compositionSearch := compositionFormula ExponentialPairing.graph SourceTraceComposition.resultGraph

def fixedSection (R : 𝚺₁.Semisentence 2) (e : ℕ) : Graph := let S := parameterGraph R
  .mkSigma “a p. !S.val p !!e a”

def universalIndex (r : ℕ → ℕ) : ℕ := r (SyntacticSearch.searchIndex universalSearch)

def compositionIndex (r : ℕ → ℕ) : ℕ := r (SyntacticSearch.searchIndex compositionSearch)

def compose (r : ℕ → ℕ) (f e : ℕ) : ℕ :=
  specialize r (compositionIndex r) (ExponentialPairing.code f e)

theorem compose_primrec {r : ℕ → ℕ} (hr : Primrec r) : Primrec₂ (compose r) :=
  (specialize_primrec hr).comp (Primrec.const _) ExponentialPairing.code_primrec

def compositionApplication (P S : 𝚺₁.Semisentence 3) (c : ℕ) : 𝚺₁.Semisentence 3 :=
  .mkSigma “j f e. ∃ p, !P.val p f e ∧ !S.val j !!c p”

def compositionGraph (R : 𝚺₁.Semisentence 2) (r : ℕ → ℕ) :=
  compositionApplication ExponentialPairing.graph (parameterGraph R) (compositionIndex r)

def sectionIndex (R : 𝚺₁.Semisentence 2) (r : ℕ → ℕ) (e : ℕ) : ℕ :=
  r (SyntacticSearch.searchIndex (fixedSection R e))

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem universal_at (e x y : M) : universalSearch.val.Evalb ![ExponentialPairing.code e x,y] ↔
    (G).val.Evalb ![e,x,y] := by
  have h : universalSearch.val.Evalb ![ExponentialPairing.code e x,y] ↔ ∃ a b : M,
      ExponentialPairing.code e x=ExponentialPairing.code a b ∧ (G).val.Evalb ![a,b,y] := by
    simp [universalSearch,universalFormula]
  rw [h]
  constructor
  · rintro ⟨a,b,hp,hg⟩
    obtain ⟨rfl,rfl⟩ := ExponentialPairing.code_injective hp
    exact hg
  · exact fun hg => ⟨e,x,rfl,hg⟩

theorem composition_at (f e x z : M) : compositionSearch.val.Evalb
    ![ExponentialPairing.code (ExponentialPairing.code f e) x,z] ↔
    ∃ y : M, (G).val.Evalb ![e,x,y] ∧ (G).val.Evalb ![f,y,z] := by
  let pair := ExponentialPairing.code (M:=M)
  have h : compositionSearch.val.Evalb ![pair (pair f e) x,z] ↔ ∃ v a g b : M,
      pair (pair f e) x = pair v a ∧ v = pair g b ∧ SourceTraceComposition.resultGraph.val.Evalb ![g,b,a,z] := by
    simp [compositionSearch,compositionFormula,pair]
  rw [h,← SourceTraceComposition.result_eval]
  constructor
  · rintro ⟨v,a,g,b,hva,hgb,hz⟩
    obtain ⟨rfl,rfl⟩ := ExponentialPairing.code_injective hva
    obtain ⟨rfl,rfl⟩ := ExponentialPairing.code_injective hgb
    exact hz
  · exact fun hz => ⟨pair f e,x,f,e,rfl,rfl,hz⟩

theorem parameter_unique (R : 𝚺₁.Semisentence 2) (hR : 𝗣𝗔 ⊢ reverseLaws R) (e a : M) :
    ∃! j : M, (parameterGraph R).val.Evalb ![j,e,a] := by
  have hh := consequence_iff.mp (Theory.Proof.sound hR) M inferInstance
  have h : (∀ i : M, ∃! j : M, R.val.Evalb ![j,i]) ∧ ∀ i j x y : M,
      R.val.Evalb ![j,i] → ((G).val.Evalb ![j,x,y] ↔ UniformTrace.graph.val.Evalb ![i,x,y]) := by
    simpa [models_iff,reverseLaws] using hh
  simpa only [parameter_eval] using h.1 (CertificateParameters.specialize (historyIndex G e) a)

theorem fixedSection_at (R : 𝚺₁.Semisentence 2) (e : ℕ) (a p : M) :
    (fixedSection R e).val.Evalb ![a,p] ↔ (parameterGraph R).val.Evalb ![p,(e:M),a] := by
  simp [fixedSection,numeral_eq_natCast_app]

theorem compositionGraph_at (R : 𝚺₁.Semisentence 2) (r : ℕ → ℕ) (j f e : M) :
    (compositionGraph R r).val.Evalb ![j,f,e] ↔
      (parameterGraph R).val.Evalb ![j,(compositionIndex r:M),ExponentialPairing.code f e] := by
  simp [compositionGraph,compositionApplication,numeral_eq_natCast_app]

end Models

theorem universal_functional : 𝗣𝗔 ⊢ functionalSentence universalSearch := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro p y z hy hz
  obtain ⟨e,x,rfl⟩ := ExponentialPairing.code_surjective p
  exact computation_functional ((universal_at _ _ _).mp hy) ((universal_at _ _ _).mp hz)

theorem composition_functional : 𝗣𝗔 ⊢ functionalSentence compositionSearch := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro p z v hz hv
  obtain ⟨k,x,rfl⟩ := ExponentialPairing.code_surjective p
  obtain ⟨f,e,rfl⟩ := ExponentialPairing.code_surjective k
  obtain ⟨y,he,hf⟩ := (composition_at _ _ _ _).mp hz
  obtain ⟨y',he',hf'⟩ := (composition_at _ _ _ _).mp hv
  obtain rfl := computation_functional he he'
  exact computation_functional hf hf'

theorem fixedSection_functional (R : 𝚺₁.Semisentence 2) (hR : 𝗣𝗔 ⊢ reverseLaws R) (e : ℕ) :
    𝗣𝗔 ⊢ functionalSentence (fixedSection R e) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,functionalSentence_eval]
  intro a p q hp hq
  exact (parameter_unique R hR (e:M) a).unique ((fixedSection_at R e _ _).mp hp) ((fixedSection_at R e _ _).mp hq)

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem realized_at (R : 𝚺₁.Semisentence 2) (hR : 𝗣𝗔 ⊢ reverseLaws R) (r : ℕ → ℕ)
    (hn : ∀ i : ℕ, R.val.Evalb ![r i,i]) (B : Graph) (hB : 𝗣𝗔 ⊢ functionalSentence B) (x y : M) :
    (G).val.Evalb ![(r (SyntacticSearch.searchIndex B):M),x,y] ↔ B.val.Evalb ![x,y] := by
  have hh := consequence_iff.mp (Theory.Proof.sound (realizes R hR r hn B hB)) M inferInstance
  rw [models_iff,uniformSentence_eval] at hh
  simpa [programSection,numeral_eq_natCast_app] using hh x y

theorem universal_eval (R : 𝚺₁.Semisentence 2) (hR : 𝗣𝗔 ⊢ reverseLaws R) (r : ℕ → ℕ)
    (hn : ∀ i : ℕ, R.val.Evalb ![r i,i]) (e x y : M) :
    (G).val.Evalb ![(universalIndex r:M),ExponentialPairing.code e x,y] ↔ (G).val.Evalb ![e,x,y] :=
  (realized_at R hR r hn universalSearch universal_functional _ y).trans (universal_at e x y)

theorem composition_eval (R : 𝚺₁.Semisentence 2) (hR : 𝗣𝗔 ⊢ reverseLaws R) (r : ℕ → ℕ)
    (hn : ∀ i : ℕ, R.val.Evalb ![r i,i]) {j f e : M} (hj : (compositionGraph R r).val.Evalb ![j,f,e]) (x z : M) :
    (G).val.Evalb ![j,x,z] ↔ ∃ y : M, (G).val.Evalb ![e,x,y] ∧ (G).val.Evalb ![f,y,z] :=
  (parameter_section R hR ((compositionGraph_at R r j f e).mp hj) x z).trans
    ((realized_at R hR r hn compositionSearch composition_functional _ z).trans (composition_at f e x z))

theorem fixedSection_eval (R : 𝚺₁.Semisentence 2) (hR : 𝗣𝗔 ⊢ reverseLaws R) (r : ℕ → ℕ)
    (hn : ∀ i : ℕ, R.val.Evalb ![r i,i]) (e : ℕ) (a p : M) : (G).val.Evalb ![(sectionIndex R r e:M),a,p] ↔
    (parameterGraph R).val.Evalb ![p,(e:M),a] :=
  (realized_at R hR r hn (fixedSection R e) (fixedSection_functional R hR e) a p).trans (fixedSection_at R e a p)

end Models

theorem parameter_nat (R : 𝚺₁.Semisentence 2) (hR : 𝗣𝗔 ⊢ reverseLaws R) (r : ℕ → ℕ)
    (hn : ∀ i : ℕ, R.val.Evalb ![r i,i]) (j e a : ℕ) :
    (parameterGraph R).val.Evalb ![j,e,a] ↔ j=specialize r e a := by
  have hs : (parameterGraph R).val.Evalb ![specialize r e a,e,a] := (parameter_eval R _ _ _).mpr (hn _)
  exact ⟨fun hj => (parameter_unique R hR e a).unique hj hs,fun h => h.symm ▸ hs⟩

theorem composition_nat (R : 𝚺₁.Semisentence 2) (hR : 𝗣𝗔 ⊢ reverseLaws R) (r : ℕ → ℕ)
    (hn : ∀ i : ℕ, R.val.Evalb ![r i,i]) (j f e : ℕ) :
    (compositionGraph R r).val.Evalb ![j,f,e] ↔ j=compose r f e := by
  rw [compositionGraph_at]
  simpa only [natCast_nat,compose] using
    parameter_nat R hR r hn j (compositionIndex r) (ExponentialPairing.code f e)

def evaluationLaws (P B S C : 𝚺₁.Semisentence 3) (u : ℕ) : ArithmeticSentence :=
  “(∀ e x y z, !B.val e x y → !B.val e x z → y=z) ∧
    (∀ e x p y, !P.val p e x → (!B.val !!u p y ↔ !B.val e x y)) ∧
    (∀ e a, ∃! j, !S.val j e a) ∧
    (∀ e a j p x y, !S.val j e a → !P.val p a x → (!B.val j x y ↔ !B.val e p y)) ∧
    (∀ f e, ∃! j, !C.val j f e) ∧
    ∀ f e j x z, !C.val j f e → (!B.val j x z ↔ ∃ y, !B.val e x y ∧ !B.val f y z)”

theorem evaluation_PA (R : 𝚺₁.Semisentence 2) (hR : 𝗣𝗔 ⊢ reverseLaws R) (r : ℕ → ℕ)
    (hn : ∀ i : ℕ, R.val.Evalb ![r i,i]) : 𝗣𝗔 ⊢ evaluationLaws ExponentialPairing.graph G
      (parameterGraph R) (compositionGraph R r) (universalIndex r) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have total (f e : M) : ∃! j : M, (compositionGraph R r).val.Evalb ![j,f,e] := by
    simpa only [compositionGraph_at] using parameter_unique R hR (compositionIndex r:M) (ExponentialPairing.code f e)
  have hu (e x p y : M) (hp : ExponentialPairing.graph.val.Evalb ![p,e,x]) :
      (G).val.Evalb ![(universalIndex r:M),p,y] ↔ (G).val.Evalb ![e,x,y] := by
    obtain rfl := (ExponentialPairing.graph_eval _ _ _).mp hp
    exact universal_eval R hR r hn e x y
  have hs (e a j p x y : M) (hj : (parameterGraph R).val.Evalb ![j,e,a])
      (hp : ExponentialPairing.graph.val.Evalb ![p,a,x]) : (G).val.Evalb ![j,x,y] ↔ (G).val.Evalb ![e,p,y] := by
    obtain rfl := (ExponentialPairing.graph_eval _ _ _).mp hp
    exact parameter_section R hR hj x y
  have hc (f e j x z : M) (hj : (compositionGraph R r).val.Evalb ![j,f,e]) :=
    composition_eval R hR r hn hj x z
  have hf (e x y z : M) := @computation_functional M _ _ e x y z
  simpa [models_iff,evaluationLaws,numeral_eq_natCast_app] using
    And.intro hf (And.intro hu (And.intro (parameter_unique (M:=M) R hR) (And.intro hs (And.intro total hc))))

def fixedSectionLaws (B S : 𝚺₁.Semisentence 3) (k e : ℕ) : ArithmeticSentence :=
  “(∀ a p, !B.val !!k a p ↔ !S.val p !!e a) ∧ ∀ a, ∃! p, !B.val !!k a p”

theorem fixedSection_PA (R : 𝚺₁.Semisentence 2) (hR : 𝗣𝗔 ⊢ reverseLaws R) (r : ℕ → ℕ)
    (hn : ∀ i : ℕ, R.val.Evalb ![r i,i]) (e : ℕ) : 𝗣𝗔 ⊢
    fixedSectionLaws G (parameterGraph R) (sectionIndex R r e) e := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h := fixedSection_eval (M:=M) R hR r hn e
  have total (a : M) : ∃! p : M, (G).val.Evalb ![(sectionIndex R r e:M),a,p] := by
    simpa only [h] using parameter_unique R hR (e:M) a
  simpa [models_iff,fixedSectionLaws,numeral_eq_natCast_app] using And.intro h total

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.TranslatedEvaluation
