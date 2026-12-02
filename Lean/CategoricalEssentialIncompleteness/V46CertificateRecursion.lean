/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46CertificateNumbering
public import CategoricalEssentialIncompleteness.V46CertificateParameters

/-! # The recursion theorem for bounded history computations

In the form used on p. 109 of Montagna, the family is provably functional in
its output. The input to diagonal search is the exponential pair of a program
and an argument. Self-specialization supplies the program number used by the family.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.CertificateNumbering
open CertificateParameters

def selfApplication (B : 𝚺₁.Semisentence 3) : Graph :=
  let E := ExponentialPairing.graph
  let S := CertificateParameters.specializationGraph
  .mkSigma “p y. ∃ d x j, !E.val p d x ∧ !S.val j d d ∧ !B.val j x y”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem selfApplication_eval (B : 𝚺₁.Semisentence 3) (d x y : M) :
    (selfApplication B).val.Evalb ![ExponentialPairing.code d x,y] ↔
      B.val.Evalb ![specialize d d,x,y] := by
  have he : (selfApplication B).val.Evalb ![ExponentialPairing.code d x,y] ↔
      ∃ a z : M, ExponentialPairing.code d x = ExponentialPairing.code a z ∧
        B.val.Evalb ![specialize a a,z,y] := by
    simp [selfApplication]
  rw [he]
  constructor
  · rintro ⟨a,z,hp,hy⟩
    obtain ⟨rfl,rfl⟩ := ExponentialPairing.code_injective hp
    exact hy
  · exact fun h => ⟨d,x,rfl,h⟩

end Models

theorem selfApplication_functional (B : 𝚺₁.Semisentence 3)
    (hb : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence B) :
    𝗣𝗔 ⊢ functionalSentence (selfApplication B) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h := consequence_iff.mp (Theory.Proof.sound hb) M inferInstance
  have hf : ∀ i x y z : M, B.val.Evalb ![i,x,y] → B.val.Evalb ![i,x,z] → y=z := by
    simpa [models_iff,KleeneComputation.functionalFamilySentence] using h
  rw [models_iff,functionalSentence_eval]
  intro p y z hy hz
  obtain ⟨d,x,rfl⟩ := ExponentialPairing.code_surjective p
  exact hf _ _ _ _ ((selfApplication_eval B d x y).mp hy) ((selfApplication_eval B d x z).mp hz)

/-- A single standard program is a PA-provable fixed point at all internal arguments. -/
theorem recursion_PA (B : 𝚺₁.Semisentence 3)
    (hb : 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence B) :
    ∃ i : ℕ, 𝗣𝗔 ⊢ KleeneComputation.recursionSentence graph B i := by
  let a := SyntacticSearch.searchIndex (selfApplication B)
  refine ⟨specialize a a, ?_⟩
  apply complete.{0} 𝗣𝗔
  intro M _ _
  have h (x y : M) : graph.val.Evalb ![((specialize a a : ℕ) : M),x,y] ↔
      B.val.Evalb ![((specialize a a : ℕ) : M),x,y] := by
    rw [least_graph,specialize_natCast,specialize_eval]
    exact (search_graph (selfApplication B) (selfApplication_functional B hb) _ _).trans
      (selfApplication_eval B (a : M) x y)
  simpa [models_iff,KleeneComputation.recursionSentence,numeral_eq_natCast_app] using h

theorem nativeParameter_PA :
    𝗣𝗔 ⊢ KleeneComputation.parameterSentence graph nativePair nativeGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  simp [models_iff, KleeneComputation.parameterSentence, nativePair,
    -KleeneComputation.graph_eval]
  rintro e a _ _ x y rfl rfl
  exact (least_graph _ x y).trans ((native_eval e a x y).trans (least_graph e _ y).symm)

/-- A PA recursion theorem for a given computation coding, together with its
pairing and parameter equations, yields a reverse translation of indices. -/
theorem reverse_of_native_recursion (K : 𝚺₀.Semisentence 3) (U : Graph)
    (hU : 𝗣𝗔 ⊢ functionalSentence U) (P S : 𝚺₁.Semisentence 3)
    (hP : 𝗣𝗔 ⊢ KleeneComputation.pairingSentence P)
    (hS : 𝗣𝗔 ⊢ KleeneComputation.parameterSentence (KleeneComputation.graph K U) P S)
    (s : ℕ → ℕ → ℕ) (hs : Primrec₂ s)
    (hnum : ∀ v e j : ℕ, S.val.Evalb ![j,v,e] ↔ j = s v e)
    (fixed : ∀ B : 𝚺₁.Semisentence 3, 𝗣𝗔 ⊢ KleeneComputation.functionalFamilySentence B →
      ∃ i : ℕ, 𝗣𝗔 ⊢ KleeneComputation.recursionSentence (KleeneComputation.graph K U) B i) :
    ∃ v : ℕ, Primrec (s v) ∧ (𝗣𝗔 ⊢ KleeneComputation.reverseSentence (KleeneComputation.graph K U) S v) ∧
      (𝗣𝗔 ⊢ KleeneComputation.roundTripSentence K U S v) ∧
      ∀ e x y : ℕ, (KleeneComputation.graph K U).val.Evalb ![s v e,x,y] ↔
        UniformTrace.graph.val.Evalb ![e,x,y] := by
  obtain ⟨v,hv,hr,hm⟩ := KleeneComputation.reverse_of_realization _ P S hP hS
    (KleeneComputation.realization_of_recursion _ fixed) s hs hnum
  exact ⟨v,hv,hr,KleeneComputation.round_trips_PA K U hU S v hr,hm⟩

theorem reverse_compiler :
    ∃ v : ℕ, Primrec (nativeParameter v) ∧ (𝗣𝗔 ⊢ KleeneComputation.reverseSentence graph nativeGraph v) ∧
      (𝗣𝗔 ⊢ KleeneComputation.roundTripSentence computation outputGraph nativeGraph v) ∧
      ∀ e x y : ℕ, graph.val.Evalb ![nativeParameter v e,x,y] ↔
        UniformTrace.graph.val.Evalb ![e,x,y] :=
  reverse_of_native_recursion computation outputGraph output_functional nativePair nativeGraph
    nativePair_PA nativeParameter_PA nativeParameter native_primrec
    (fun v e j => nativeGraph_eval j v e) recursion_PA

end CategoricalEssentialIncompleteness.V46.CertificateNumbering
