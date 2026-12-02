/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PrintedSyntaxPaths

/-! # Composition of the prefixed sort-stack paths in Proposition 6.5 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FailureOfComposition.CodedObjectMembership
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding SyntacticSyntax.Postfix
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Add the same stack beneath every lower stack along the path. -/
def framedEdge (edge tail : M) : M := ⟪π₁ edge, Words.append (π₂ edge) tail⟫

def frameEdgesBlueprint : VecRec.Blueprint 1 where
  nil := .mkSigma “o tail. o = 0”
  adjoin := .mkSigma “o edge path ih tail. ∃ l s t e, !pi₁Def.val l edge ∧
    !pi₂Def.val s edge ∧ !Words.appendDef.val t s tail ∧ !pairDef.val e l t ∧ !adjoinDef.val o e ih”

def frameEdgesConstruction : VecRec.Construction M frameEdgesBlueprint where
  nil _ := 0
  adjoin v edge _ ih := adjoin (framedEdge edge (v 0)) ih
  nil_defined := .mk fun _ => by simp [frameEdgesBlueprint]
  adjoin_defined := .mk fun _ => by simp [frameEdgesBlueprint, framedEdge]

def frameEdges (path tail : M) : M := frameEdgesConstruction.result ![tail] path

instance frameEdges_defined :
    𝚺₁-Function₂ (frameEdges : M → M → M) via frameEdgesBlueprint.resultDef := .mk fun v => by
  simpa [frameEdges, Matrix.constant_eq_singleton] using
    (frameEdgesConstruction (M := M)).eval_resultDef v
instance frameEdges_definable : 𝚺₁-Function₂ (frameEdges : M → M → M) :=
  frameEdges_defined.to_definable
instance frameEdges_definable' (Γ n) : Γ-[n+1]-Function₂ (frameEdges : M → M → M) :=
  frameEdges_definable.of_sigmaOne

@[simp] theorem frameEdges_nil (s : M) : frameEdges 0 s = 0 := by
  simp [frameEdges, frameEdgesConstruction]

@[simp] theorem frameEdges_adjoin (e p s : M) :
    frameEdges (adjoin e p) s = adjoin (framedEdge e s) (frameEdges p s) := by
  simp [frameEdges, frameEdgesConstruction]

@[simp] theorem length_frameEdges (p s : M) : len (frameEdges p s) = len p := by
  induction p using adjoin_ISigma1.pi1_succ_induction
  · definability
  case nil => simp
  case adjoin e p ih => simp [ih]

theorem entry_frameEdges (p s i : M) (hi : i < len p) :
    nth (frameEdges p s) i = framedEdge (nth p i) s := by
  induction p using adjoin_ISigma1.pi1_succ_induction generalizing i
  · unfold framedEdge
    definability
  case nil => simp at hi
  case adjoin e p ih =>
    rcases zero_or_succ i with rfl | ⟨j, rfl⟩
    · simp
    · simpa using ih j (by simpa using hi)

private theorem sorts_append (u v : M) : sorts (Words.append u v) = Words.append (sorts u) (sorts v) := by
  induction u using adjoin_ISigma1.pi1_succ_induction
  · definability
  case nil => simp
  case adjoin block u ih => simp [ih]

variable (a b : RawPolynomial)

theorem left_entry (u v i : M) (hi : i < len u) :
    nth (decorate a b (Words.append u v)) i = nth (decorate a b u) i := by
  have hlen : i < len (Words.append u v) := by rw [Words.len_append]; exact lt_of_lt_of_le hi (by simp)
  rw [entry_decorate a b _ i hlen, entry_decorate a b _ i hi, Words.nth_append_left u v i hi]
  unfold lowerAt
  rw [prefix_congr a b (Words.append u v) u (i+1) 1
    (fun j hj => Words.nth_append_left u v j (lt_of_lt_of_le hj (Arithmetic.succ_le_iff_lt.mpr hi)))]

theorem right_entry (u v middle i : M) (hu : run a b u 1 = middle+1)
    (hv : run a b v 1 ≠ 0) (hi : i < len v) :
    nth (decorate a b (Words.append u v)) (len u+i) =
      framedEdge (nth (decorate a b v) i) (sorts middle) := by
  have hlen : len u + i < len (Words.append u v) := by simpa using add_lt_add_left hi (len u)
  have hn := successful_prefix a b v (i+1) (Arithmetic.succ_le_iff_lt.mpr hi) hv
  rcases zero_or_succ (runPrefix a b v (i+1) 1) with hzero | ⟨out, hpos⟩
  · exact False.elim (hn hzero)
  have hframe : runPrefix a b v (i+1) (middle+1) = Words.append out middle + 1 := by
    simpa using prefix_frame a b v (i+1) 0 out middle (by simpa using hpos)
  have hpush := hn
  rw [prefix_succ] at hpush
  have htop := step_target a b _ _ hpush
  rw [← prefix_succ, hpos] at htop
  simp only [statusSort_succ, add_tsub_cancel_right, add_left_inj] at htop
  have hout : out ≠ 0 := by
    intro hz
    simp [hz] at htop
  rcases nil_or_adjoin out with hz | ⟨block, tail, rfl⟩
  · exact False.elim (hout hz)
  rw [entry_decorate a b _ _ hlen, entry_decorate a b _ i hi, Words.nth_append_right]
  simp [framedEdge, lowerAt, add_assoc, prefix_append, hu, hframe, hpos, sorts_append]

/-- The left path is traversed first. Each edge of the right path retains
its label and gains the stack left by the first traversal. -/
theorem decorate_append (u v middle : M) (hu : run a b u 1 = middle+1)
    (hv : run a b v 1 ≠ 0) :
    decorate a b (Words.append u v) = Words.append (decorate a b u)
      (frameEdges (decorate a b v) (sorts middle)) := by
  apply nth_ext' (len u + len v) (by simp) (by simp)
  intro i hi
  rcases lt_or_ge i (len u) with hleft | hright
  · rw [left_entry a b u v i hleft, Words.nth_append_left _ _ _ (by simpa using hleft)]
  · let j := i - len u
    have he : len u + j = i := add_tsub_cancel_of_le hright
    have hj : j < len v := lt_of_add_lt_add_left (he ▸ hi : len u + j < len u + len v)
    rw [← he, right_entry a b u v middle j hu hv hj, ← length_decorate a b u,
      Words.nth_append_right, entry_frameEdges _ _ _ (by simpa using hj)]

/-- A final constructor appends exactly one labelled edge to the ordered
paths already traversed by its children. -/
theorem decorate_snoc (w r : M) :
    decorate a b (concat w r) = concat (decorate a b w) ⟪r, lowerAt a b (concat w r) (len w)⟫ := by
  apply nth_ext' (len w+1) (by simp) (by simp)
  intro i hi
  rcases lt_or_eq_of_le (Arithmetic.lt_succ_iff_le.mp hi) with h | rfl
  · rw [concat_nth_lt _ _ (by simpa using h), ← Words.append_singleton w r]
    exact left_entry a b w _ i h
  · rw [entry_decorate a b _ _ (by simp), concat_nth_len, ← length_decorate a b w, concat_nth_len]

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
