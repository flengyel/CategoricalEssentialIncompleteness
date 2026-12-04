/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticWordSelector
public import CategoricalEssentialIncompleteness.V46ArithmeticIndexedFibersAxioms

/-! # The axiom subobject and its numeral fibers in Proposition 8.5

The two coordinates of an axiom label are the original program index and
the constructor-record word of the sentence tested by that program.
Inclusions of the predicates act by the identity on their respective words. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits

namespace CategoricalEssentialIncompleteness.V46.ArithmeticWordAxiomFibers
open NamedArithmeticSignature SyntacticPredicates SyntacticLists ArithmeticIndexedFibers
open ArithmeticWordSelector
local notation "S" => ArithmeticWordSentences.predicate
local notation "J" => realization 𝗣𝗔
local notation "E" => ArithmeticIndexedAxioms.parameter
local notation "S₀" => ArithmeticWordSentences.object

abbrev productPredicate := ExponentialProducts.carrier variableSymbols (S)
abbrev productChart := ExponentialProducts.productIso 𝗣𝗔 variableSymbols (S)

def productIso : (J).obj productPredicate ≅ (E) ⨯ (S₀) :=
  (J).mapIso (productChart).symm ≪≫ asIso (prodComparison (J) variableSymbols (S)) ≪≫
    prod.mapIso (ArithmeticOmegaComparison.omegaIso 𝗣𝗔).symm (Iso.refl _)

variable (G : 𝚺₁.Semisentence 3)

def coefficient : Carrier :=
  let A := wordAxioms G
  let P := ExponentialPairing.graph
  .mkSigma “w. ∃ e z, !P.val w e z ∧ !A.val e z”

def fiber (e : ℕ) : Carrier :=
  let A := wordAxioms G
  .mkSigma “z. !A.val !!(e) z”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem coefficient_eval (w : M) : (coefficient G).val.Evalb ![w] ↔
    ∃ e z : M, w = ExponentialPairing.code e z ∧ (wordAxioms G).val.Evalb ![e,z] := by
  simp [coefficient]

theorem coefficient_code (e z : M) : (coefficient G).val.Evalb ![ExponentialPairing.code e z] ↔
    (wordAxioms G).val.Evalb ![e,z] := by
  rw [coefficient_eval]
  constructor
  · rintro ⟨e',z',he,h⟩
    obtain ⟨rfl,rfl⟩ := ExponentialPairing.code_injective he
    exact h
  · exact fun h => ⟨e,z,rfl,h⟩

@[simp] theorem fiber_eval (e : ℕ) (z : M) : (fiber G e).val.Evalb ![z] ↔
    (wordAxioms G).val.Evalb ![(e : M),z] := by simp [fiber,numeral_eq_natCast_app]

theorem axiom_sentence (e z : M) (h : (wordAxioms G).val.Evalb ![e,z]) : (S).val.Evalb ![z] :=
  ((wordAxioms_eval G e z).mp h).1

end Models

theorem coefficient_support : 𝗣𝗔 ⊢ inclusionSentence (coefficient G) productPredicate := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,inclusionSentence_eval]
  intro w hw
  obtain ⟨e,z,rfl,h⟩ := (coefficient_eval G w).mp hw
  exact (ExponentialProducts.carrier_eval _ _ _).mpr ⟨e,z,rfl,variables_eval e,axiom_sentence G e z h⟩

theorem fiber_support (e : ℕ) : 𝗣𝗔 ⊢ inclusionSentence (fiber G e) (S) := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff,inclusionSentence_eval]
  exact fun z h => axiom_sentence G (e : M) z ((fiber_eval G e z).mp h)

abbrev inclusion := representedArrow 𝗣𝗔 (GraphMorphism.inclusion (coefficient_support G))
abbrev fiberInclusion (e : ℕ) := representedArrow 𝗣𝗔 (GraphMorphism.inclusion (fiber_support G e))

def axiomArrow : (J).obj (coefficient G) ⟶ (E) ⨯ (S₀) := (J).map (inclusion G) ≫ productIso.hom

instance : Mono (axiomArrow G) := by unfold axiomArrow; infer_instance

def numeralPair (e : ℕ) : @Quiver.Hom (PredicateCategory 𝗣𝗔) _ (S) productPredicate :=
  rawNumeralPair (S) e ≫ (ExponentialProducts.rawProductIso 𝗣𝗔 variableSymbols (S)).hom

theorem numeralPair_value (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (e : ℕ) (z : Obj 𝗣𝗔 M (S)) :
    ((F 𝗣𝗔 M).map (numeralPair e) z).val = ExponentialPairing.code (e : M) z.val := by
  rw [numeralPair, Functor.map_comp_apply]
  let p := (F 𝗣𝗔 M).map (rawNumeralPair (S) e) z
  have h := PredicateInterpretation.value_graph 𝗣𝗔 M (ExponentialProducts.encode 𝗣𝗔 variableSymbols (S)) p
  change (ExponentialProducts.encodeGraph variableSymbols (S)).val.Evalb ![p.val,_] at h
  rw [show p.val = Arithmetic.pair (e : M) z.val from rawNumeralPair_value M (S) e z] at h
  exact ((ExponentialProducts.encodeGraph_pair variableSymbols (S) (e : M) z.val _).mp h).2.2

theorem numeralPair_realized (e : ℕ) : (J).map (numeralPair e) ≫ productIso.hom = fiberMap e (S₀) := by
  have p : numeralPair e ≫ (productChart).inv =
      prod.lift (C := PredicateCategory 𝗣𝗔) (predicateTerminalFrom (S) ≫ numeralPredicate e)
        (@CategoryStruct.id (PredicateCategory 𝗣𝗔) _ (S)) := by
    simpa [numeralPair, ExponentialProducts.productIso, ExponentialProducts.chosenRawProductIso,
      Category.assoc] using rawNumeralPair_product (S) e
  have h := raw_pair_realization (predicateEquivalence 𝗣𝗔)
    (SyntacticPredicates.terminalIsTerminal 𝗣𝗔) realizedTerminalIso (ArithmeticOmegaComparison.omegaIso 𝗣𝗔)
    (numeralPredicate e) (complementPredicateInclusion e) (numeralData e) (baseData e (S₀))
    (numeralPair e) (productChart).inv p
  simpa only [productIso,Iso.trans_hom,Functor.mapIso_hom,asIso_hom,prod.mapIso_hom,Iso.symm_hom,
    Iso.refl_hom,predicateEquivalence,Functor.asEquivalence_functor,fiberMap] using h

def embeddingGraph (e : ℕ) : FailureOfComposition.ProofSearch.Graph :=
  let A := fiber G e
  let P := ExponentialPairing.graph
  .mkSigma “z w. !A.val z ∧ !P.val w !!(e) z”

@[simp] theorem embeddingGraph_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e : ℕ) (z w : M) :
    (embeddingGraph G e).val.Evalb ![z,w] ↔ (fiber G e).val.Evalb ![z] ∧ w = ExponentialPairing.code (e : M) z := by
  simp [embeddingGraph,numeral_eq_natCast_app]

def embedding (e : ℕ) : GraphMorphism 𝗣𝗔 (fiber G e) (coefficient G) where
  graph := embeddingGraph G e
  support := by
    apply complete.{0} 𝗣𝗔
    intro M _ _
    rw [models_iff,supportSentence_eval]
    intro z w h
    obtain ⟨hz,rfl⟩ := (embeddingGraph_eval G e z w).mp h
    exact ⟨hz,(coefficient_code G _ z).mpr ((fiber_eval G e z).mp hz)⟩
  total := by
    apply complete.{0} 𝗣𝗔
    intro M _ _
    rw [models_iff,totalSentence_eval]
    exact fun z hz => ⟨_,(embeddingGraph_eval G e z _).mpr ⟨hz,rfl⟩,
      fun w hw => ((embeddingGraph_eval G e z w).mp hw).2⟩

abbrev embed (e : ℕ) := representedArrow 𝗣𝗔 (embedding G e)

theorem embed_value (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (e : ℕ) (z : Obj 𝗣𝗔 M (fiber G e)) :
    ((F 𝗣𝗔 M).map (embed G e) z).val = ExponentialPairing.code (e : M) z.val :=
  ((embeddingGraph_eval G e z.val _).mp (PredicateInterpretation.value_graph 𝗣𝗔 M (embedding G e) z)).2

theorem square (e : ℕ) : embed G e ≫ inclusion G = fiberInclusion G e ≫ numeralPair e := by
  apply PredicateInterpretation.jointly_faithful 𝗣𝗔
  intro M _ _
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  simp only [Functor.map_comp_apply, inclusion, fiberInclusion, PredicateInterpretation.map_inclusion_val,
    embed_value,numeralPair_value]

theorem predicate_pullback (e : ℕ) : IsPullback (embed G e) (fiberInclusion G e) (inclusion G) (numeralPair e) := by
  apply SyntacticDerivation.OptionPullbacks.predicate_of_models 𝗣𝗔 (square G e)
  intro M _ _
  apply (Types.isPullback_iff _ _ _ _).mpr
  refine ⟨?_,?_,?_⟩
  · simpa only [Functor.map_comp] using congrArg (F 𝗣𝗔 M).map (square G e)
  · intro x y h
    exact Subtype.ext (by simpa only [fiberInclusion,PredicateInterpretation.map_inclusion_val] using congrArg Subtype.val h.2)
  · intro a z h
    have hv : a.val = ExponentialPairing.code (e : M) z.val := by
      simpa only [inclusion,PredicateInterpretation.map_inclusion_val,numeralPair_value] using congrArg Subtype.val h
    have hz := (fiber_eval G e z.val).mpr ((coefficient_code G (e : M) z.val).mp (hv ▸ a.property))
    let x : Obj 𝗣𝗔 M (fiber G e) := ⟨z.val,hz⟩
    exact ⟨x,Subtype.ext ((embed_value G M e x).trans hv.symm),
      Subtype.ext (PredicateInterpretation.map_inclusion_val 𝗣𝗔 M (fiber_support G e) x)⟩

theorem numeral_square (e : ℕ) : IsPullback ((J).map (embed G e)) ((J).map (fiberInclusion G e))
    (axiomArrow G) (fiberMap e (S₀)) := by
  apply ((predicate_pullback G e).map (J)).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) productIso
  · simp
  · simp
  · simp [axiomArrow]
  · simpa only [Iso.refl_hom,Category.id_comp] using numeralPair_realized e

end CategoricalEssentialIncompleteness.V46.ArithmeticWordAxiomFibers
