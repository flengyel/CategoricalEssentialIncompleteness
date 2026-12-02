/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneHistoryComparison

/-! # Translating computation histories into a numbering of partial recursive functions

Montagna uses PA representability of functional existential graphs on p. 109 and
the formalized parameter theorem on p. 108. A single instance of representability
applied to the evaluator, followed by specialization at its first argument,
translates all program indices. The pairing belongs to the target numbering.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneComputation

/-- The relation `P(p,e,x)` assigns codes to inputs and recovers their two coordinates. -/
def pairingSentence (P : 𝚺₁.Semisentence 3) : ArithmeticSentence :=
  “(∀ e x, ∃ p, !P.val p e x) ∧
    ∀ p e x f z, !P.val p e x → !P.val p f z → e = f ∧ x = z”

def pairedHistory (P : 𝚺₁.Semisentence 3) : Graph := let H := UniformTrace.graph
  .mkSigma “p y. ∃ i x, !P.val p i x ∧ !H.val i x y”

/-- The output of the parameter function is the first coordinate of `S`. -/
def parameterSentence (G P S : 𝚺₁.Semisentence 3) : ArithmeticSentence :=
  “(∀ i e, ∃ j, !S.val j i e) ∧
    ∀ i e j p x y, !S.val j i e → !P.val p e x → (!G.val j x y ↔ !G.val i p y)”

def programSection (G : 𝚺₁.Semisentence 3) (i : ℕ) : Graph :=
  .mkSigma “p y. !G.val !!(i) p y”

/-- Equality of outputs for all internal program indices, inputs and results. -/
def reverseSentence (G S : 𝚺₁.Semisentence 3) (v : ℕ) : ArithmeticSentence := let H := UniformTrace.graph
  “∀ e, (∃ j, !S.val j !!(v) e) ∧
    ∀ j x y, !S.val j !!(v) e → (!G.val j x y ↔ !H.val e x y)”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem pair_properties (P : 𝚺₁.Semisentence 3) (hP : 𝗣𝗔 ⊢ pairingSentence P) :
    (∀ e x : M, ∃ p : M, P.val.Evalb ![p,e,x]) ∧
    ∀ p e x f z : M, P.val.Evalb ![p,e,x] → P.val.Evalb ![p,f,z] → e=f ∧ x=z := by
  have h := consequence_iff.mp (Theory.Proof.sound hP) M inferInstance
  simpa [models_iff,pairingSentence] using h

private theorem paired_history_at (P : 𝚺₁.Semisentence 3) (hP : 𝗣𝗔 ⊢ pairingSentence P)
    (p e x y : M) (hp : P.val.Evalb ![p,e,x]) :
    (pairedHistory P).val.Evalb ![p,y] ↔ UniformTrace.graph.val.Evalb ![e,x,y] := by
  have he : (pairedHistory P).val.Evalb ![p,y] ↔
      ∃ f z : M, P.val.Evalb ![p,f,z] ∧ UniformTrace.graph.val.Evalb ![f,z,y] := by
    simp [pairedHistory]
  rw [he]
  constructor
  · rintro ⟨f,z,hpz,hy⟩
    have ⟨hf,hz⟩ := (pair_properties P hP (M := M)).2 p e x f z hp hpz
    subst f
    subst z
    exact hy
  · exact fun h => ⟨e,x,hp,h⟩

end Models

theorem pairedHistory_functional (P : 𝚺₁.Semisentence 3) (hP : 𝗣𝗔 ⊢ pairingSentence P) :
    𝗣𝗔 ⊢ functionalSentence (pairedHistory P) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff, functionalSentence_eval]
  intro p y z hy hz
  have ha : ∃ e x : M, P.val.Evalb ![p,e,x] ∧ UniformTrace.graph.val.Evalb ![e,x,y] := by
    simpa [pairedHistory] using hy
  obtain ⟨e,x,hp,hy'⟩ := ha
  exact UniformTrace.output_unique e x y z hy' ((paired_history_at P hP p e x z hp).mp hz)

theorem reverse_at_program (G P S : 𝚺₁.Semisentence 3) (hP : 𝗣𝗔 ⊢ pairingSentence P)
    (hS : 𝗣𝗔 ⊢ parameterSentence G P S) (v : ℕ)
    (hv : 𝗣𝗔 ⊢ uniformSentence (programSection G v) (pairedHistory P)) :
    𝗣𝗔 ⊢ reverseSentence G S v := by
  apply complete.{0} 𝗣𝗔
  intro M _ hM
  have hs := consequence_iff.mp (Theory.Proof.sound hS) M hM
  have hu := consequence_iff.mp (Theory.Proof.sound hv) M hM
  rw [models_iff, uniformSentence_eval] at hu
  have hs' : (∀ i e : M, ∃ j : M, S.val.Evalb ![j,i,e]) ∧
      ∀ i e j p x y : M, S.val.Evalb ![j,i,e] → P.val.Evalb ![p,e,x] →
        (G.val.Evalb ![j,x,y] ↔ G.val.Evalb ![i,p,y]) := by
    simpa [models_iff,parameterSentence] using hs
  have hresult (e : M) : (∃ j : M, S.val.Evalb ![j,(v : M),e]) ∧
      ∀ j x y : M, S.val.Evalb ![j,(v : M),e] →
        (G.val.Evalb ![j,x,y] ↔ UniformTrace.graph.val.Evalb ![e,x,y]) := by
    refine ⟨hs'.1 (v : M) e,?_⟩
    intro j x y hj
    obtain ⟨p,hp⟩ := (pair_properties P hP (M := M)).1 e x
    have hx : G.val.Evalb ![(v : M),p,y] ↔ (pairedHistory P).val.Evalb ![p,y] := by
      simpa [programSection,numeral_eq_natCast_app] using hu p y
    exact (hs'.2 (v : M) e j p x y hj hp).trans (hx.trans (paired_history_at P hP p e x y hp))
  simpa [models_iff,reverseSentence,numeral_eq_natCast_app] using hresult

/-- PA realization of functional existential graphs and the native parameter theorem give a
primitive-recursive index translation. Its PA proof applies to nonstandard programs as well. -/
theorem reverse_of_realization (G P S : 𝚺₁.Semisentence 3) (hP : 𝗣𝗔 ⊢ pairingSentence P)
    (hS : 𝗣𝗔 ⊢ parameterSentence G P S)
    (realize : ∀ B : Graph, 𝗣𝗔 ⊢ functionalSentence B →
      ∃ v : ℕ, 𝗣𝗔 ⊢ uniformSentence (programSection G v) B)
    (s : ℕ → ℕ → ℕ) (hs : Primrec₂ s)
    (hnum : ∀ v e j : ℕ, S.val.Evalb ![j,v,e] ↔ j = s v e) :
    ∃ v : ℕ, Primrec (s v) ∧ (𝗣𝗔 ⊢ reverseSentence G S v) ∧
      ∀ e x y : ℕ, G.val.Evalb ![s v e,x,y] ↔ UniformTrace.graph.val.Evalb ![e,x,y] := by
  obtain ⟨v,hv⟩ := realize (pairedHistory P) (pairedHistory_functional P hP)
  have hr := reverse_at_program G P S hP hS v hv
  refine ⟨v,hs.comp (Primrec.const v) Primrec.id,hr,?_⟩
  have h := consequence_iff.mp (Theory.Proof.sound hr) ℕ inferInstance
  have h' : ∀ e : ℕ, (∃ j : ℕ, S.val.Evalb ![j,v,e]) ∧
      ∀ j x y : ℕ, S.val.Evalb ![j,v,e] →
        (G.val.Evalb ![j,x,y] ↔ UniformTrace.graph.val.Evalb ![e,x,y]) := by
    simpa [models_iff,reverseSentence,numeral_eq_natCast_app,natCast_nat] using h
  exact fun e x y => (h' e).2 (s v e) x y ((hnum _ _ _).mpr rfl)

def functionalFamilySentence (B : 𝚺₁.Semisentence 3) : ArithmeticSentence :=
  “∀ i x y z, !B.val i x y → !B.val i x z → y=z”

def recursionSentence (G B : 𝚺₁.Semisentence 3) (i : ℕ) : ArithmeticSentence :=
  “∀ x y, !G.val !!(i) x y ↔ !B.val !!(i) x y”

/-- Theorem 2.13 of Feferman in the form used by Montagna on p. 109
specializes to PA realization of any functional graph by ignoring its index argument. -/
theorem realization_of_recursion (G : 𝚺₁.Semisentence 3)
    (fixed : ∀ B : 𝚺₁.Semisentence 3, 𝗣𝗔 ⊢ functionalFamilySentence B →
      ∃ i : ℕ, 𝗣𝗔 ⊢ recursionSentence G B i)
    (B : Graph) (hb : 𝗣𝗔 ⊢ functionalSentence B) :
    ∃ i : ℕ, 𝗣𝗔 ⊢ uniformSentence (programSection G i) B := by
  let family : 𝚺₁.Semisentence 3 := .mkSigma “i x y. !B.val x y”
  have hf : 𝗣𝗔 ⊢ functionalFamilySentence family := by
    apply complete.{0} 𝗣𝗔
    intro M _ hM
    have he := consequence_iff.mp (Theory.Proof.sound hb) M hM
    rw [models_iff,functionalSentence_eval] at he
    simpa [models_iff,functionalFamilySentence,family] using he
  obtain ⟨i,hi⟩ := fixed family hf
  refine ⟨i,?_⟩
  apply complete.{0} 𝗣𝗔
  intro M _ hM
  have he := consequence_iff.mp (Theory.Proof.sound hi) M hM
  simpa [models_iff,uniformSentence,recursionSentence,programSection,family] using he

def roundTripSentence (K : 𝚺₀.Semisentence 3) (U : Graph) (S : 𝚺₁.Semisentence 3)
    (v : ℕ) : ArithmeticSentence :=
  let I := indexGraph K U
  let G := graph K U
  let H := UniformTrace.graph
  “(∀ e i j x y, !I.val i e → !S.val j !!(v) i → (!G.val j x y ↔ !G.val e x y)) ∧
    ∀ e i j x y, !S.val i !!(v) e → !I.val j i → (!H.val j x y ↔ !H.val e x y)”

/-- Each composite index translation preserves the graph for all internal arguments. -/
theorem round_trips_PA (K : 𝚺₀.Semisentence 3) (U : Graph) (hU : 𝗣𝗔 ⊢ functionalSentence U)
    (S : 𝚺₁.Semisentence 3) (v : ℕ) (hr : 𝗣𝗔 ⊢ reverseSentence (graph K U) S v) :
    𝗣𝗔 ⊢ roundTripSentence K U S v := by
  apply complete.{0} 𝗣𝗔
  intro M _ hM
  let G := graph K U
  have hu := consequence_iff.mp (Theory.Proof.sound hr) M hM
  have hu' : ∀ e : M, (∃ j : M, S.val.Evalb ![j,(v : M),e]) ∧
      ∀ j x y : M, S.val.Evalb ![j,(v : M),e] →
        (G.val.Evalb ![j,x,y] ↔ UniformTrace.graph.val.Evalb ![e,x,y]) := by
    simpa [models_iff,reverseSentence,numeral_eq_natCast_app,G] using hu
  have h₁ (e i j x y : M) (hi : (indexGraph K U).val.Evalb ![i,e])
      (hj : S.val.Evalb ![j,(v : M),i]) : G.val.Evalb ![j,x,y] ↔ G.val.Evalb ![e,x,y] := by
    obtain rfl := (indexGraph_eval K U i e).mp hi
    exact ((hu' _).2 j x y hj).trans (historyIndex_graph K U hU e x y)
  have h₂ (e i j x y : M) (hi : S.val.Evalb ![i,(v : M),e])
      (hj : (indexGraph K U).val.Evalb ![j,i]) :
      UniformTrace.graph.val.Evalb ![j,x,y] ↔ UniformTrace.graph.val.Evalb ![e,x,y] := by
    obtain rfl := (indexGraph_eval K U j i).mp hj
    exact (historyIndex_graph K U hU i x y).trans ((hu' e).2 i x y hi)
  simpa [models_iff,roundTripSentence,numeral_eq_natCast_app,G] using And.intro h₁ h₂

end CategoricalEssentialIncompleteness.V46.KleeneComputation
