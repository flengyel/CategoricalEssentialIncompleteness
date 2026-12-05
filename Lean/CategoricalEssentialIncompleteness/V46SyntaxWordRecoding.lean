/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxRecordTranslations

/-! # Changing every constructor record in an internal syntax word -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition.CodedObjectMembership
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
namespace RecordExpression

def mapBlueprint (e : RecordExpression) : VecRec.Blueprint 0 where
  nil := .mkSigma “o. o = 0”
  adjoin := let E := e.graph
    .mkSigma “o a tail ih. ∃ b, !E.val b a ∧ !adjoinDef.val o b ih”

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
def mapConstruction (e : RecordExpression) : VecRec.Construction M (mapBlueprint e) where
  nil _ := 0
  adjoin _ a _ ih := adjoin (e.eval a) ih
  nil_defined := .mk fun v => by simp [mapBlueprint]
  adjoin_defined := .mk fun v => by simp [mapBlueprint]

def map (e : RecordExpression) (w : M) : M := (mapConstruction e).result ![] w
def mapGraph (e : RecordExpression) : 𝚺₁.Semisentence 2 := (mapBlueprint e).resultDef

@[simp] theorem map_zero (e : RecordExpression) : e.map (0 : M) = 0 := by
  simp [map,mapConstruction]

@[simp] theorem map_cons (e : RecordExpression) (a w : M) :
    e.map (adjoin a w) = adjoin (e.eval a) (e.map w) := by simp [map,mapConstruction]

instance map_defined (e : RecordExpression) : 𝚺₁-Function₁ (e.map : M → M) via e.mapGraph :=
  (mapConstruction e).result_defined
instance map_definable (e : RecordExpression) : 𝚺₁-Function₁ (e.map : M → M) :=
  (map_defined e).to_definable
instance map_definable' (e : RecordExpression) (Γ n) : Γ-[n+1]-Function₁ (e.map : M → M) :=
  (map_definable e).of_sigmaOne

@[simp] theorem mapGraph_eval (e : RecordExpression) (v w : M) :
    e.mapGraph.val.Evalb ![v,w] ↔ v = e.map w := (map_defined e).iff

@[simp] theorem len_map (e : RecordExpression) (w : M) : len (e.map w) = len w := by
  induction w using adjoin_ISigma1.pi1_succ_induction
  · definability
  case nil => simp
  case adjoin a w ih => simp [ih]

theorem nth_map (e : RecordExpression) (w i : M) (hi : i < len w) :
    nth (e.map w) i = e.eval (nth w i) := by
  induction w using adjoin_ISigma1.pi1_succ_induction generalizing i
  · definability
  case nil => simp at hi
  case adjoin a w ih =>
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · simp
    · simpa using ih i (by simpa using hi)

@[simp] theorem map_append (e : RecordExpression) (v w : M) :
    e.map (SyntacticSyntax.Words.append v w) =
      SyntacticSyntax.Words.append (e.map v) (e.map w) := by
  induction v using adjoin_ISigma1.pi1_succ_induction
  · definability
  case nil => simp
  case adjoin a v ih => simp [ih]

@[simp] theorem map_snoc (e : RecordExpression) (w a : M) :
    e.map (concat w a) = concat (e.map w) (e.eval a) := by
  rw [← SyntacticSyntax.Words.append_singleton,map_append,map_cons,map_zero,
    SyntacticSyntax.Words.append_singleton]

theorem map_inverse_on_word (e f : RecordExpression) (w : M)
    (h : ∀ i < len w, f.eval (e.eval (nth w i)) = nth w i) : f.map (e.map w) = w := by
  apply nth_ext' (len w) (by simp) rfl
  intro i hi
  rw [nth_map _ _ i (by simpa using hi),nth_map _ _ i hi,h i hi]

theorem map_primrec (e : RecordExpression) : Primrec (e.map (M := ℕ)) := by
  have hs : Primrec (fun p : ℕ × (ℕ × List ℕ × ℕ) => adjoin (e.eval p.2.1) p.2.2.2) :=
    SyntacticSyntax.NatVectors.adjoin_primrec.comp (e.eval_primrec.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have step : Primrec₂ (fun (_ : ℕ) (t : ℕ × List ℕ × ℕ) =>
      (mapConstruction (M := ℕ) e).adjoin ![] t.1 (SyntacticSyntax.NatVectors.pack t.2.1) t.2.2) :=
    Primrec.to₂ hs
  have h := SyntacticSyntax.NatVectors.vecRec_primrec (mapConstruction (M := ℕ) e)
    (fun _ : ℕ => ![]) (Primrec.const 0) step
  exact h.comp (Primrec.pair (Primrec.const 0) Primrec.id)

end RecordExpression
end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
