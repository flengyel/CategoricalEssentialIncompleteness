/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46DerivationOccurrenceAlgebra
public import CategoricalEssentialIncompleteness.V46DerivationOccurrenceWitnesses

/-! # Concatenation of row witnesses for derivation constructors -/

@[expose] public section
noncomputable section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical

namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal

open SyntacticSyntax.Words

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The three vectors contain corresponding occurrences, conclusions and witnesses. -/
def Rows (test : M → M → M → Prop) (occ val prf : M) : Prop :=
  len val = len occ ∧ len prf = len occ ∧
    ∀ j < len occ, test (nth occ j) (nth val j) (nth prf j)

/-- In each component the concatenation keeps every earlier entry and then every later entry. -/
theorem Rows.append {test : M → M → M → Prop} {a b v w p s : M}
    (h : Rows test a v p) (k : Rows test b w s) :
    Rows test (append a b) (append v w) (append p s) := by
  refine ⟨by simp [h.1,k.1],by simp [h.2.1,k.2.1],?_⟩
  intro j hj
  rw [len_append] at hj
  by_cases ha : j < len a
  · rw [nth_append_left _ _ _ ha,nth_append_left _ _ _ (h.1.symm ▸ ha),
      nth_append_left _ _ _ (h.2.1.symm ▸ ha)]
    exact h.2.2 j ha
  · obtain ⟨z,rfl⟩ := exists_add_of_le (le_of_not_gt ha)
    have hb : z < len b := by simpa using hj
    rw [nth_append_right a b z,← h.1,nth_append_right v w z, h.1,← h.2.1,
      nth_append_right p s z]
    exact k.2.2 z hb

/-- Each child contributes its own two supplied lists even when two child codes coincide. -/
theorem Rows.join {test : M → M → M → Prop} (n : ℕ)
    (occ val prf : Fin n → M) (rows : ∀ k, Rows test (occ k) (val k) (prf k)) :
    Rows test (joinVectors n occ) (joinVectors n val) (joinVectors n prf) := by
  induction n with
  | zero => simp [joinVectors,Rows]
  | succ n ih =>
    exact Rows.append (rows 0) (ih (Fin.tail occ) (Fin.tail val) (Fin.tail prf) (fun j => rows j.succ))

theorem Rows.singleton {test : M → M → M → Prop} {d z h : M} (node : test d z h) :
    Rows test (adjoin d 0) (adjoin z 0) (adjoin h 0) := by
  refine ⟨by simp,by simp,?_⟩
  intro j hj
  have : j = 0 := Arithmetic.lt_one_iff_eq_zero.mp (by simpa using hj)
  simpa [this] using node

/-- Concatenate the two actual child lists and append the supplied root entries. -/
theorem node_witness_rows (q : Relation) {N n : ℕ} (bound : n ≤ N) (r : M)
    (x val prf : Fin n → M) (z h : M)
    (shape : ∀ j, occurrenceVector N (x j) ≠ 0)
    (child : ∀ j, Rows
      (fun d a b : M => (FiniteSigmaOne.witnessMatrix (row q)).val.Evalb ![b,Arithmetic.pair d a])
      (occurrenceVector N (x j)) (ExponentialLists.decode (val j)) (ExponentialLists.decode (prf j)))
    (root : (FiniteSigmaOne.witnessMatrix (row q)).val.Evalb ![h,Arithmetic.pair (node n r x) z]) :
    let v := concat (joinVectors n (fun j => ExponentialLists.decode (val j))) z
    let s := concat (joinVectors n (fun j => ExponentialLists.decode (prf j))) h
    Rows (fun d a b : M => (FiniteSigmaOne.witnessMatrix (row q)).val.Evalb ![b,Arithmetic.pair d a])
      (occurrenceVector N (node n r x)) v s ∧
    (witnessed q).val.Evalb ![ExponentialLists.encode v,occurrenceVector N (node n r x)] := by
  dsimp only
  rw [occurrence_node bound,ite_eq_left shape]
  have hr := Rows.append
    (Rows.join n _ _ _ child)
    (Rows.singleton (test := fun d a b : M =>
      (FiniteSigmaOne.witnessMatrix (row q)).val.Evalb ![b,Arithmetic.pair d a]) root)
  simp only [append_singleton] at hr
  refine ⟨hr,?_⟩
  have he (v w : M) : (witnessed q).val.Evalb ![v,w] ↔
      ∃ b : M, len w = ExponentialLists.length v ∧ len w = ExponentialLists.length b ∧
        ∀ i < len w,(FiniteSigmaOne.witnessMatrix (row q)).val.Evalb
          ![ExponentialLists.entry b i,Arithmetic.pair (nth w i) (ExponentialLists.entry v i)] := by
    simp [witnessed,pair_defined.iff]
  apply (he _ _).mpr
  refine ⟨ExponentialLists.encode (concat (joinVectors n (fun j => ExponentialLists.decode (prf j))) h),
    ?_,?_,?_⟩
  · simpa only [ExponentialLists.length_encode] using hr.1.symm
  · simpa only [ExponentialLists.length_encode] using hr.2.1.symm
  · simpa only [ExponentialLists.entry_encode] using hr.2.2

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
