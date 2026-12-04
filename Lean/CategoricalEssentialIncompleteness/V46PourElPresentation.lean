/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticIndexedPAEnumeration
public import CategoricalEssentialIncompleteness.V46NamedHilbertPropositional

/-! # The positive-premise presentation in Section 8.3

In the calculus of Appendix A.5 the logical axioms have no premises.
In Pour-El's presentation each logical axiom is inferred from the same
chosen sentence axiom. The set of additional sentence axioms is arbitrary. -/

@[expose] public section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

namespace CategoricalEssentialIncompleteness.V46.PourElPresentation
open NamedArithmeticSignature SyntacticPredicates
abbrev Fm := NamedArithmeticSignature.Formula
abbrev Sentence := {φ : Fm // φ.freeVariables = []}

/-- The seven schemes of Appendix A.5, with their named-substitution conditions. -/
inductive LogicalAxiom : Fm → Prop
  | one (φ ψ : Fm) : LogicalAxiom (.imp φ (.imp ψ φ))
  | two (φ ψ χ : Fm) : LogicalAxiom (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | three (φ ψ : Fm) : LogicalAxiom (.imp (.imp (.neg ψ) (.neg φ)) (.imp φ ψ))
  | instantiation (x : ℕ) (φ : Fm) (t : NamedArithmeticSignature.Term) (ψ : Fm)
      (free : φ.FreeFor x t) (subst : φ.substitute x t = some ψ) : LogicalAxiom (.imp (.all x φ) ψ)
  | distribution (x : ℕ) (φ ψ : Fm) (absent : x ∉ φ.freeVariables) :
      LogicalAxiom (.imp (.all x (.imp φ ψ)) (.imp φ (.all x ψ)))
  | reflexivity (t : NamedArithmeticSignature.Term) : LogicalAxiom (.equal t t)
  | equality (x : ℕ) (φ : Fm) (u t : NamedArithmeticSignature.Term) (ψ χ : Fm)
      (hu : φ.FreeFor x u) (ht : φ.FreeFor x t)
      (su : φ.substitute x u = some ψ) (st : φ.substitute x t = some χ) :
      LogicalAxiom (.imp (.equal u t) (.imp ψ χ))

/-- The premises of the logical-axiom rule are fixed throughout a derivation. -/
inductive Derives (A : Set Sentence) (premises : List Fm) : Fm → Prop
  | «axiom» (s : Sentence) (member : s ∈ A) : Derives A premises s.val
  | logical {φ : Fm} (scheme : LogicalAxiom φ)
      (proofs : ∀ p ∈ premises, Derives A premises p) : Derives A premises φ
  | generalization (x : ℕ) {φ : Fm} (h : Derives A premises φ) : Derives A premises (.all x φ)
  | modusPonens {φ ψ : Fm} (left : Derives A premises φ) (right : Derives A premises (.imp φ ψ)) :
      Derives A premises ψ

private theorem leaf {A : Set Sentence} {φ : Fm} (h : LogicalAxiom φ) : Derives A [] φ :=
  .logical h (by simp)

private theorem changePremises {A : Set Sentence} {p q : List Fm}
    (available : ∀ ψ ∈ q, Derives A q ψ) {φ : Fm} (h : Derives A p φ) : Derives A q φ := by
  induction h with
  | «axiom» s hs => exact .axiom s hs
  | logical scheme _ _ => exact .logical scheme available
  | generalization x _ ih => exact .generalization x ih
  | modusPonens _ _ ihp ihi => exact .modusPonens ihp ihi

theorem derives_iff (A W : Set Sentence) (b : Sentence) (hb : b ∈ A) (φ : Fm) :
    Derives (A ∪ W) [b.val] φ ↔ Derives (A ∪ W) [] φ := by
  refine ⟨changePremises (by simp), changePremises ?_⟩
  intro p hp
  simp only [List.mem_singleton] at hp
  subst p
  exact .axiom b (Or.inl hb)

def axioms (Γ : Carrier) : Set Sentence :=
  {s | Γ.val.Evalb ![NamedArithmeticSignature.formulaCode s.val]}

private theorem ofHilbert {Γ : Carrier} {A : Set Sentence} (hA : axioms Γ ⊆ A)
    {φ : Fm} (h : SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound Γ φ) :
    Derives A [] φ := by
  induction h with
  | «axiom» ψ he hs => exact .axiom ⟨ψ, hs⟩ (hA he)
  | one φ ψ => exact leaf (.one φ ψ)
  | two φ ψ χ => exact leaf (.two φ ψ χ)
  | three φ ψ => exact leaf (.three φ ψ)
  | instantiation x φ t ψ hf hs => exact leaf (.instantiation x φ t ψ hf hs)
  | distribution x φ ψ ha => exact leaf (.distribution x φ ψ ha)
  | reflexivity t => exact leaf (.reflexivity t)
  | equality x φ u t ψ χ hu ht su st => exact leaf (.equality x φ u t ψ χ hu ht su st)
  | generalization x _ ih => exact .generalization x ih
  | modusPonens _ _ ihp ihi => exact .modusPonens ihp ihi

theorem hilbert_iff (Γ : Carrier) (φ : Fm) : Derives (axioms Γ) [] φ ↔
    SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound Γ φ := by
  refine ⟨?_, ofHilbert (Set.Subset.refl _)⟩
  intro h
  induction h with
  | «axiom» s hs => exact .axiom s.val hs s.property
  | logical scheme _ _ =>
    cases scheme with
    | one φ ψ => exact .one φ ψ
    | two φ ψ χ => exact .two φ ψ χ
    | three φ ψ => exact .three φ ψ
    | instantiation x φ t ψ hf hs => exact .instantiation x φ t ψ hf hs
    | distribution x φ ψ ha => exact .distribution x φ ψ ha
    | reflexivity t => exact .reflexivity t
    | equality x φ u t ψ χ hu ht su st => exact .equality x φ u t ψ χ hu ht su st
  | generalization x _ ih => exact .generalization x ih
  | modusPonens _ _ ihp ihi => exact .modusPonens ihp ihi

private abbrev emptyAxioms : Carrier := .mkSigma “x. 0 = 1”

private theorem pureProof {A : Set Sentence} {φ : Fm}
    (h : SyntacticNamedHilbert.Derives functionSymbols relationSymbols bound emptyAxioms φ) :
    Derives A [] φ := by
  apply ofHilbert (Γ := emptyAxioms) _ h
  intro s hs
  simp [axioms, emptyAxioms] at hs

private theorem imply {A : Set Sentence} (φ : Fm) {ψ : Fm} (h : Derives A [] ψ) :
    Derives A [] (.imp φ ψ) := .modusPonens h (leaf (.one ψ φ))

/-- Generalization in the deduction theorem uses closedness of the discharged sentence. -/
theorem deduction {A : Set Sentence} (s : Sentence) {ψ : Fm} (h : Derives (insert s A) [] ψ) :
    Derives A [] (.imp s.val ψ) := by
  induction h with
  | «axiom» t ht =>
    rcases Set.mem_insert_iff.mp ht with rfl | ha
    · exact pureProof (NamedHilbertPropositional.implication_identity _ _ _ _ _)
    · exact imply _ (.axiom t ha)
  | logical scheme _ _ => exact imply _ (leaf scheme)
  | @generalization x φ _ ih =>
    have absent : x ∉ s.val.freeVariables := by simp [s.property]
    exact .modusPonens (.generalization x ih) (leaf (.distribution x _ φ absent))
  | @modusPonens φ ψ _ _ ihp ihi =>
    exact .modusPonens ihp (.modusPonens ihi (leaf (.two _ φ ψ)))

def Consistent (A : Set Sentence) (p : List Fm) : Prop :=
  ∀ s : Sentence, ¬ (Derives A p s.val ∧ Derives A p (.neg s.val))

theorem essential_consistency (A W : Set Sentence) (b s : Sentence) (hb : b ∈ A)
    (hn : ¬ Derives (A ∪ W) [b.val] (.neg s.val)) :
    Consistent (insert s (A ∪ W)) [b.val] := by
  intro t both
  have positive := changePremises (q := []) (by simp) both.1
  have negative := changePremises (q := []) (by simp) both.2
  have contradiction := Derives.modusPonens positive (Derives.modusPonens negative
    (pureProof (NamedHilbertPropositional.negation_forward _ _ _ _ t.val)))
  have refutation := Derives.modusPonens (deduction s contradiction)
    (pureProof (NamedHilbertPropositional.negation_reverse _ _ _ _ s.val))
  exact hn ((derives_iff A W b hb _).mpr refutation)

private theorem mem_axioms (Γ : Carrier) (φ : Fm) (closed : φ.freeVariables = [])
    (h : Γ.val.Evalb ![NamedArithmeticSignature.formulaCode φ]) :
    (⟨φ, closed⟩ : Sentence) ∈ axioms Γ := h

private theorem nonempty_of_seed (φ : Fm) (hφ : ArithmeticNamedAxiomComparison.PASeed φ) :
    (axioms ArithmeticIndexedPAEnumeration.axiomCodes).Nonempty := by
  exact ⟨_, mem_axioms _ _ (ArithmeticNamedAxiomComparison.canonicalClosure_sentence φ)
    (ArithmeticIndexedPAEnumeration.canonicalClosure_mem φ hφ)⟩

theorem pa_has_axiom : (axioms ArithmeticIndexedPAEnumeration.axiomCodes).Nonempty :=
  nonempty_of_seed _ .zeroLtOne

end CategoricalEssentialIncompleteness.V46.PourElPresentation
