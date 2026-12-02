/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneLeastComputation

/-! # The output reader on unsuccessful computation records

For a fixed bounded computation test, two readers agreeing on successful
records give the same least-stage trace and the same evaluation graph.
-/

@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
open CategoricalEssentialIncompleteness.V46

namespace CategoricalEssentialIncompleteness.V46.KleeneComputation

variable (K : 𝚺₀.Semisentence 3) (U V : Graph)
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem trace_of_equivalent_tests (L : 𝚺₀.Semisentence 3) (e x q y : M)
    (tests : ∀ r : M, K.val.Evalb ![e,x,r] ↔ L.val.Evalb ![e,x,r])
    (readers : K.val.Evalb ![e,x,q] → (U.val.Evalb ![q,y] ↔ V.val.Evalb ![q,y])) :
    (trace K U).val.Evalb ![e,x,q,y] ↔ (trace L V).val.Evalb ![e,x,q,y] := by
  rw [trace_eval, trace_eval, least_eval, least_eval]
  constructor
  · rintro ⟨⟨hk, least⟩, hu⟩
    exact ⟨⟨(tests q).mp hk, fun r hr hl => least r hr ((tests r).mpr hl)⟩, (readers hk).mp hu⟩
  · rintro ⟨⟨hl, least⟩, hv⟩
    have hk := (tests q).mpr hl
    exact ⟨⟨hk, fun r hr ha => least r hr ((tests r).mp ha)⟩, (readers hk).mpr hv⟩

theorem trace_congr (e x q y : M)
    (agree : K.val.Evalb ![e,x,q] → (U.val.Evalb ![q,y] ↔ V.val.Evalb ![q,y])) :
    (KleeneComputation.trace K U).val.Evalb ![e,x,q,y] ↔
      (KleeneComputation.trace K V).val.Evalb ![e,x,q,y] :=
  trace_of_equivalent_tests K U V K e x q y (fun _ => Iff.rfl) agree

theorem graph_congr (e x y : M)
    (agree : ∀ q : M, K.val.Evalb ![e,x,q] → (U.val.Evalb ![q,y] ↔ V.val.Evalb ![q,y])) :
    (KleeneComputation.graph K U).val.Evalb ![e,x,y] ↔
      (KleeneComputation.graph K V).val.Evalb ![e,x,y] := by
  rw [KleeneComputation.graph_eval, KleeneComputation.graph_eval]
  exact exists_congr fun q => trace_congr K U V e x q y (agree q)

def readerAgreement : ArithmeticSentence :=
  “∀ e x q y, !K.val e x q → (!U.val q y ↔ !V.val q y)”

def readerTraceAgreement : ArithmeticSentence :=
  let A := trace K U
  let B := trace K V
  let G := graph K U
  let J := graph K V
  “(∀ e x q y, !A.val e x q y ↔ !B.val e x q y) ∧
    ∀ e x y, !G.val e x y ↔ !J.val e x y”

theorem reader_agreement_PA (h : 𝗣𝗔 ⊢ readerAgreement K U V) :
    𝗣𝗔 ⊢ readerTraceAgreement K U V := by
  apply complete.{0} 𝗣𝗔
  intro M _ hM
  have ha : ∀ e x q y : M, K.val.Evalb ![e, x, q] →
      (U.val.Evalb ![q, y] ↔ V.val.Evalb ![q, y]) := by
    have hv := consequence_iff.mp (Theory.Proof.sound h) M hM
    simpa [models_iff, readerAgreement] using hv
  suffices (∀ e x q y : M, (trace K U).val.Evalb ![e, x, q, y] ↔
        (trace K V).val.Evalb ![e, x, q, y]) ∧
      ∀ e x y : M, (graph K U).val.Evalb ![e, x, y] ↔ (graph K V).val.Evalb ![e, x, y] by
    simpa [models_iff, readerTraceAgreement] using this
  exact ⟨fun e x q y => trace_congr K U V e x q y (ha e x q y),
    fun e x y => graph_congr K U V e x y fun q => ha e x q y⟩

def testAgreement (L : 𝚺₀.Semisentence 3) : ArithmeticSentence :=
  “∀ e x q, !K.val e x q ↔ !L.val e x q”

def computationAgreement (L : 𝚺₀.Semisentence 3) : ArithmeticSentence :=
  let A := trace K U
  let B := trace L V
  let G := graph K U
  let H := graph L V
  “(∀ e x q y, !A.val e x q y ↔ !B.val e x q y) ∧ ∀ e x y, !G.val e x y ↔ !H.val e x y”

theorem equivalent_computations_PA (L : 𝚺₀.Semisentence 3) (ht : 𝗣𝗔 ⊢ testAgreement K L)
    (hr : 𝗣𝗔 ⊢ readerAgreement K U V) : 𝗣𝗔 ⊢ computationAgreement K U V L := by
  apply complete.{0} 𝗣𝗔
  intro M _ hM
  have ht' : ∀ e x q : M, K.val.Evalb ![e,x,q] ↔ L.val.Evalb ![e,x,q] := by
    simpa [models_iff, testAgreement] using consequence_iff.mp (Theory.Proof.sound ht) M hM
  have hr' : ∀ e x q y : M, K.val.Evalb ![e,x,q] →
      (U.val.Evalb ![q,y] ↔ V.val.Evalb ![q,y]) := by
    simpa [models_iff, readerAgreement] using consequence_iff.mp (Theory.Proof.sound hr) M hM
  have traces (e x q y : M) := trace_of_equivalent_tests K U V L e x q y (ht' e x) (hr' e x q y)
  have graphs (e x y : M) : (graph K U).val.Evalb ![e,x,y] ↔ (graph L V).val.Evalb ![e,x,y] := by
    rw [graph_eval, graph_eval]
    exact exists_congr fun q => traces e x q y
  simpa [models_iff, computationAgreement] using And.intro traces graphs


end CategoricalEssentialIncompleteness.V46.KleeneComputation
