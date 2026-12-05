/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticUniformIndependent
public import CategoricalEssentialIncompleteness.V46KleeneEquationalEvaluation
public import CategoricalEssentialIncompleteness.V46KleeneHistoryComparison

/-! # Indexed PA extensions under a translation of program indices

In Theorem 8.6 the index enumerates additional axioms by the domain of its program.
A translation preserving that domain preserves each standard axiom instance, every
finite derivation from the instances, and consistency of the indexed extension.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneIndexedTheories
open SyntacticPredicates NamedArithmeticSignature

def axiomGraph (A : Carrier) (G : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 2 :=
  let S := ArithmeticIndexedAxioms.sentencePredicate
  .mkSigma “e z. !S.val z ∧ (!A.val z ∨ ∃ y, !G.val e z y)”

theorem axiomGraph_eval {M : Type} [ORingStructure M]
    (A : Carrier) (G : 𝚺₁.Semisentence 3) (e z : M) :
    (axiomGraph A G).val.Evalb ![e, z] ↔ ArithmeticIndexedAxioms.sentencePredicate.val.Evalb ![z] ∧
      (A.val.Evalb ![z] ∨ ∃ y : M, G.val.Evalb ![e, z, y]) := by
  simp [axiomGraph]

/-- The axiom predicate for a specified program graph and standard program index. -/
def axioms (G : 𝚺₁.Semisentence 3) (e : ℕ) : Carrier :=
  let A := axiomGraph ArithmeticIndexedPAEnumeration.axiomCodes G
  .mkSigma “z. !A.val !!(e) z”

theorem axioms_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (G : 𝚺₁.Semisentence 3) (e : ℕ) (z : M) :
    (axioms G e).val.Evalb ![z] ↔ ArithmeticIndexedAxioms.sentencePredicate.val.Evalb ![z] ∧
      (ArithmeticIndexedPAEnumeration.axiomCodes.val.Evalb ![z] ∨
        ∃ y : M, G.val.Evalb ![(e : M), z, y]) := by
  simp [axioms, axiomGraph_eval, numeral_eq_natCast_app]

def boundedFiberSentence (K : 𝚺₀.Semisentence 3) (U : Graph) (A : Carrier) : ArithmeticSentence :=
  let C := KleeneComputation.indexGraph K U
  let P := axiomGraph A (KleeneComputation.graph K U)
  let H := ArithmeticIndexedAxioms.axiomGraph A
  “∀ e j z, !C.val j e → (!P.val e z ↔ !H.val j z)”

theorem bounded_fibers_PA (K : 𝚺₀.Semisentence 3) (U : Graph) (hU : 𝗣𝗔 ⊢ functionalSentence U)
    (A : Carrier) : 𝗣𝗔 ⊢ boundedFiberSentence K U A := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  suffices ∀ e j z : M, j = KleeneComputation.historyIndex K U e →
      ((axiomGraph A (KleeneComputation.graph K U)).val.Evalb ![e, z] ↔
        (ArithmeticIndexedAxioms.axiomGraph A).val.Evalb ![j, z]) by
    simpa [models_iff, boundedFiberSentence] using this
  rintro e _ z rfl
  simp only [axiomGraph_eval, ArithmeticIndexedAxioms.axiomGraph_eval,
    KleeneComputation.historyIndex_graph K U hU]

theorem axioms_agree {G : 𝚺₁.Semisentence 3} {e j : ℕ}
    (domains : ∀ z : ℕ, (∃ y : ℕ, G.val.Evalb ![e, z, y]) ↔
      ∃ y : ℕ, UniformTrace.graph.val.Evalb ![j, z, y]) (z : ℕ) :
    (axioms G e).val.Evalb ![z] ↔ (ArithmeticUniformIndependent.gamma j).val.Evalb ![z] := by
  rw [axioms_eval, ArithmeticIndexedAxioms.fiberAxioms_eval]
  simp only [natCast_nat, domains]

theorem extends_PA (G : 𝚺₁.Semisentence 3) (e : ℕ) :
    ArithmeticNamedAxiomComparison.ExtendsPA (axioms G e) := by
  intro φ hφ
  refine SyntacticNamedHilbert.Derives.axiom φ ?_ hφ.1
  apply (axioms_eval G e (formulaCode φ)).mpr
  exact ⟨(ArithmeticIndexedPAEnumeration.sentence_formulaCode φ).mpr hφ.1,
    Or.inl ((ArithmeticIndexedPAEnumeration.axiomCodes_standard _).mpr ⟨φ, hφ, rfl⟩)⟩

/-- Completeness applied to a consistent standard fiber supplies a model of its sentence axioms. -/
theorem fiber_model (G : 𝚺₁.Semisentence 3) (e : ℕ)
    (hc : Entailment.Consistent (ArithmeticNamedProofConnectives.system (axioms G e))) :
    ∃ (M : Type) (s : ORingStructure M), letI := s;
      ∀ ρ : ℕ → M, NamedGammaSoundness.Models functionSymbols relationSymbols bound (axioms G e)
        ArithmeticNamedTranslation.functions ArithmeticNamedTranslation.relations ρ :=
  NamedGammaModel.exists_model_all_assignments (axioms G e) (extends_PA G e) hc

private theorem transport {A B : Carrier}
    (h : ∀ z : ℕ, A.val.Evalb ![z] → B.val.Evalb ![z]) {φ : Formula}
    (d : SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound A φ) :
    SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound B φ := by
  induction d with
  | «axiom» φ hp hs => exact .axiom φ (h _ hp) hs
  | one φ ψ => exact .one φ ψ
  | two φ ψ χ => exact .two φ ψ χ
  | three φ ψ => exact .three φ ψ
  | instantiation x φ t ψ hf hs => exact .instantiation x φ t ψ hf hs
  | distribution x φ ψ hx => exact .distribution x φ ψ hx
  | reflexivity t => exact .reflexivity t
  | equality x φ u t ψ χ hu ht hs hr => exact .equality x φ u t ψ χ hu ht hs hr
  | generalization x _ ih => exact .generalization x ih
  | modusPonens _ _ ih hi => exact .modusPonens ih hi

theorem derives_iff {A B : Carrier} (h : ∀ z : ℕ, A.val.Evalb ![z] ↔ B.val.Evalb ![z])
    (φ : Formula) : SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound A φ ↔
      SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound B φ :=
  ⟨transport (fun z => (h z).mp), transport (fun z => (h z).mpr)⟩

theorem consistent_iff {A B : Carrier} (h : ∀ z : ℕ, A.val.Evalb ![z] ↔ B.val.Evalb ![z]) :
    Entailment.Consistent (ArithmeticNamedProofConnectives.system A) ↔
      Entailment.Consistent (ArithmeticNamedProofConnectives.system B) := by
  rw [Entailment.consistent_iff_exists_unprovable, Entailment.consistent_iff_exists_unprovable]
  apply exists_congr
  intro φ
  apply not_congr
  exact (NamedHilbertPropositional.system_provable_iff functionSymbols relationSymbols bound
    (ArithmeticNamedProofConnectives.system A) φ).trans ((derives_iff h φ).trans
      (NamedHilbertPropositional.system_provable_iff functionSymbols relationSymbols bound
        (ArithmeticNamedProofConnectives.system B) φ).symm)

theorem equational_axioms (e z : ℕ) :
    (axioms KleeneEquational.Arithmetization.graph e).val.Evalb ![z] ↔
      (ArithmeticUniformIndependent.gamma (KleeneEquational.Arithmetization.compile e)).val.Evalb
        ![z] :=
  axioms_agree (fun x => exists_congr fun y =>
    (KleeneEquational.Arithmetization.compile_eval e x y).symm) z

theorem bounded_axioms (K : 𝚺₀.Semisentence 3) (U : Graph) (hU : 𝗣𝗔 ⊢ functionalSentence U)
    (e z : ℕ) : (axioms (KleeneComputation.graph K U) e).val.Evalb ![z] ↔
      (ArithmeticUniformIndependent.gamma (KleeneComputation.historyIndex K U e)).val.Evalb ![z] :=
  axioms_agree (fun x => exists_congr fun y =>
    (KleeneComputation.historyIndex_graph K U hU e x y).symm) z

end CategoricalEssentialIncompleteness.V46.KleeneIndexedTheories
