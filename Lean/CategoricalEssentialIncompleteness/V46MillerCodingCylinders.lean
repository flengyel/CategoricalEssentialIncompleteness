/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCodingUnanimity
public import CategoricalEssentialIncompleteness.V46MillerCutDyadicBoxes

/-! # Images of cylinders under a computable address pairing

For the representation in Lemma 9.1, a computable procedure expresses the image
of a finite binary cylinder as a finite union of closed dyadic boxes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding
open Set Cut.Boxes

private def addresses (g : ℕ → ℕ) : ℕ → List ℕ := Nat.rec [] (fun k L => L ++ [g k])

private theorem addresses_eq (g : ℕ → ℕ) (k : ℕ) : addresses g k = (List.range k).map g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change addresses g k ++ [g k] = _
    simp [List.range_succ, ih]

private theorem addresses_computable {g : ℕ → ℕ} (hg : Computable g) :
    Computable (addresses g) := by
  exact (Computable.nat_rec Computable.id (Computable.const ([] : List ℕ))
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.fst.comp Computable.snd))).to₂).of_eq
    (fun _ => rfl)

private def bound (L : List ℕ) := L.foldr (fun i r => max (i+1) r) 0

private theorem bound_primrec : Primrec bound :=
  Primrec.list_foldr Primrec.id (Primrec.const 0) (Primrec.nat_max.comp
    (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂

private theorem lt_bound {i : ℕ} {L : List ℕ} (h : i ∈ L) : i < bound L := by
  induction L with
  | nil => simp at h
  | cons k L ih =>
    change i < max (k+1) (bound L)
    rcases List.mem_cons.mp h with rfl | h'
    · exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
    · exact (ih h').trans_le (le_max_right _ _)

private def compatibleDigits (w : Word) (L : List ℕ) (s : Word) : Prop :=
  ∀ k ∈ List.range s.length, (w[(L[k]?).getD 0]?).getD 0 = (s[k]?).getD 0

private instance (w : Word) (L : List ℕ) (s : Word) : Decidable (compatibleDigits w L s) :=
  inferInstanceAs (Decidable (∀ k ∈ List.range s.length,
    (w[(L[k]?).getD 0]?).getD 0 = (s[k]?).getD 0))

private theorem compatibleDigits_primrec : PrimrecRel
    (fun w : Word => fun v : List ℕ × Word => compatibleDigits w v.1 v.2) := by
  let A := Word × (List ℕ × Word)
  have hw : Primrec (fun p : ℕ × A => p.2.1) := Primrec.fst.comp Primrec.snd
  have hl : Primrec (fun p : ℕ × A => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs : Primrec (fun p : ℕ × A => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hi := (Primrec.list_getD (0 : ℕ)).comp hl Primrec.fst
  have hr : PrimrecRel (fun k : ℕ => fun a : A =>
      (a.1[(a.2.1[k]?).getD 0]?).getD 0 = (a.2.2[k]?).getD 0) :=
    Primrec.eq.comp ((Primrec.list_getD (0 : Fin 2)).comp hw hi)
      ((Primrec.list_getD (0 : Fin 2)).comp hs Primrec.fst)
  exact (hr.forall_mem_list.comp
    (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
    Primrec.id).of_eq (fun _ => Iff.rfl)

private def expanded (L : List ℕ) (s : Word) : List Word :=
  (FiniteCover.words (bound L)).filter (fun w => decide (compatibleDigits w L s))

private theorem expanded_primrec : Primrec₂ expanded :=
  ((PrimrecRel.listFilter compatibleDigits_primrec).comp
    (FiniteCover.words_primrec.comp (bound_primrec.comp Primrec.fst)) Primrec.id).of_eq
    (fun _ => rfl)

private theorem expansion (π : ℕ ≃ ℕ) (s : Word) (q : Bits) :
    q ∈ Cut.cylinderUnion (expanded (addresses π.symm s.length) s) ↔
      q ∘ π.symm ∈ cylinder s := by
  let L := addresses π.symm s.length
  have getL (k : ℕ) (hk : k < s.length) : (L[k]?).getD 0 = π.symm k := by
    simp [L, addresses_eq, hk]
  have lb (k : ℕ) (hk : k < s.length) : π.symm k < bound L := by
    apply lt_bound
    simpa [L, addresses_eq] using List.mem_map_of_mem (f := π.symm) (List.mem_range.mpr hk)
  constructor
  · rintro ⟨w,hw,hq⟩
    obtain ⟨hl,hm⟩ := List.mem_filter.mp hw
    have len := FiniteCover.mem_words_length hl
    have cond : compatibleDigits w L s := of_decide_eq_true hm
    apply (mem_cylinder_iff _ _).mpr
    intro k hk
    have h := cond k (List.mem_range.mpr hk)
    rw [getL k hk] at h
    have hk' : π.symm k < w.length := len ▸ lb k hk
    exact ((mem_cylinder_iff q w).mp hq _ hk').trans
      (by simpa [List.getElem?_eq_getElem, hk, hk'] using h)
  · intro h
    let w := bitPrefix q (bound L)
    refine ⟨w, List.mem_filter.mpr ⟨FiniteCover.mem_words_of_length (by simp [w, L]), ?_⟩,
      mem_cylinder_prefix _ _⟩
    apply decide_eq_true
    intro k hkr
    have hk := List.mem_range.mp hkr
    rw [getL k hk]
    have g := (mem_cylinder_iff (q ∘ π.symm) s).mp h k hk
    simpa [w, hk, lb k hk, prefix_getElem, Function.comp_def] using g

/-- An effectively produced finite list of closed dyadic boxes is the image of
each finite binary cylinder for the supplied pairing. -/
theorem cylinder_boxes (b : ℕ × ℕ ≃ ℕ) (hb : Computable b) :
    ∃ boxes : Word → List BoxCode, Computable boxes ∧
      ∀ s, union (boxes s) = decodeName b '' cylinder s := by
  let π := namePermutation b
  let ls (s : Word) := addresses π.symm s.length
  have hl : Computable ls :=
    (addresses_computable (computable_inverse π (namePermutation_computable b hb))).comp
      Computable.list_length
  refine ⟨fun s => boxesOfWords (expanded (ls s) s), boxesOfWords_primrec.to_comp.comp
    (expanded_primrec.to_comp.comp hl Computable.id), ?_⟩
  intro s
  rw [boxesOfWords_image]
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q ∘ π.symm, (expansion π s q).mp hq, decodeName_inverse b q⟩
  · rintro ⟨p,hp,rfl⟩
    refine ⟨p ∘ π, (expansion π s _).mpr ?_, decodeName_canonical b p⟩
    simpa [Function.comp_def] using hp

end CategoricalEssentialIncompleteness.V46.Miller.Coding
