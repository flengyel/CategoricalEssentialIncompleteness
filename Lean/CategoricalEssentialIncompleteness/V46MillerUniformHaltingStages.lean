/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCutDyadicBoxes

/-! # Finite halting stages at fixed program and input indices

The finite-stage proof of unanimity in Section 9.1 requires separate indices
for the program and its input. Fixing the input in every machine transition
preserves evaluations on both finite and infinite oracles. -/

@[expose] public section
noncomputable section
open Set Encodable Denumerable

namespace CategoricalEssentialIncompleteness.V46.Miller.Unanimity.Stages

open OracleProgram

/-- Replace the numerical input by n and carry the oracle continuation state unchanged. -/
def onInput (c : Code) (n : ℕ) : Code := .comp c (.pair (.const n) .right)

theorem onInput_run (c : Code) (n : ℕ) (o : Oracle) (k s : ℕ) :
    run (onInput c n) o k s = run c o n s := by
  have transition (u : ℕ) :
      (onInput c n).eval (Nat.pair k u) = c.eval (Nat.pair n u) := by
    simp [onInput, Nat.Partrec.Code.eval, Seq.seq, Bind.bind]
    exact Part.bind_some _ _
  have h : step (onInput c n) o k = step c o n := by
    funext u
    exact congrArg (fun b : Part ℕ => b.bind (execute o)) (transition u)
  exact congrArg (fun f => PFun.fix f s) h

def index (e n : ℕ) : ℕ := encode (onInput (ofNat Code e) n)

theorem index_computable : Computable₂ index :=
  (Computable.encode.comp (Nat.Partrec.Code.primrec₂_comp.to_comp.comp
    ((Computable.ofNat Code).comp Computable.fst)
    (Nat.Partrec.Code.primrec₂_pair.to_comp.comp
      (Nat.Partrec.Code.primrec_const.to_comp.comp Computable.snd)
      (Computable.const Nat.Partrec.Code.right)))).to₂

theorem halting_word (e n m : ℕ) (s : Word) :
    HaltsOn (index e n, index e n) m s ↔ HaltsOn (e,n) m s := by
  change m ∈ run (ofNat Code (encode _)) (tableOracle _) (index e n) 0 ↔
    m ∈ run (ofNat Code e) (tableOracle _) n 0
  rw [Denumerable.ofNat_encode, onInput_run]

/-- Stage zero has no enumerated words. Thereafter both bounds of the finite
certificate search increase at each stage. -/
def words (e n m : ℕ) : ℕ → List Word
  | 0 => []
  | t+1 => Cut.stageWords (index e n) m t

theorem words_computable : Computable (fun a : ((ℕ × ℕ) × ℕ) × ℕ =>
    words a.1.1.1 a.1.1.2 a.1.2 a.2) := by
  let A := ((ℕ × ℕ) × ℕ) × ℕ
  have he : Computable (fun a : A => index a.1.1.1 a.1.1.2) :=
    (index_computable.comp Computable.fst Computable.snd).comp (Computable.fst.comp Computable.fst)
  have hc : Computable (fun a : A => (index a.1.1.1 a.1.1.2,a.1.2)) :=
    Computable.pair he (Computable.snd.comp Computable.fst)
  have hs : Computable₂ (fun (a : A) t => Cut.stageWords (index a.1.1.1 a.1.1.2) a.1.2 t) :=
    (Cut.stageWords_primrec.to_comp.comp (Computable.pair (hc.comp Computable.fst) Computable.snd)).to₂
  exact (Computable.nat_casesOn Computable.snd (Computable.const []) hs).of_eq (by
    rintro ⟨u,t⟩; cases t <;> rfl)

def halting (e n m t : ℕ) : Set Bits := Cut.cylinderUnion (words e n m t)

@[simp] theorem halting_zero (e n m : ℕ) : halting e n m 0 = ∅ := Cut.cylinderUnion_nil

theorem halting_open (e n m t : ℕ) : IsOpen (halting e n m t) :=
  Cut.cylinderUnion_isOpen _

theorem halting_monotone (e n m : ℕ) : Monotone (halting e n m) := by
  intro t u h
  cases t with
  | zero => simp
  | succ t =>
    cases u with
    | zero => omega
    | succ u => exact Cut.haltingStage_mono (index e n) m (by omega : t ≤ u)

theorem halting_union (e n m : ℕ) (p : Bits) :
    (∃ t, p ∈ halting e n m t) ↔ m ∈ numberedEval e p n := by
  rw [numberedEval_graph]
  constructor
  · rintro ⟨t, s, hs, hp⟩
    cases t with
    | zero => exact False.elim (List.not_mem_nil hs)
    | succ t =>
      exact ⟨s,(halting_word e n m s).mp (Cut.stageWords_sound _ m t s hs),hp⟩
  · rintro ⟨s, hs, hp⟩
    obtain ⟨t,ht⟩ := Cut.stageWords_complete (index e n) m s ((halting_word e n m s).mpr hs)
    exact ⟨t+1,s,ht,hp⟩

/-- The list of closed dyadic boxes is computable uniformly in e, n, m and t. -/
def badBoxes (e n m t : ℕ) : List Cut.Boxes.BoxCode :=
  Cut.Boxes.boxesOfWords (Cut.complementWords (words e n m t))

theorem badBoxes_computable : Computable (fun a : ((ℕ × ℕ) × ℕ) × ℕ =>
    badBoxes a.1.1.1 a.1.1.2 a.1.2 a.2) :=
  Cut.Boxes.boxesOfWords_primrec.to_comp.comp (Cut.complementWords_primrec.to_comp.comp words_computable)

theorem badBoxes_spec (e n m t : ℕ) :
    Cut.Boxes.union (badBoxes e n m t) = rho '' (halting e n m t)ᶜ := by
  rw [badBoxes, Cut.Boxes.boxesOfWords_image, halting, Cut.complement_cylinderUnion]

theorem outside_iff (e n m t : ℕ) (z : Point) :
    z ∉ Cut.Boxes.union (badBoxes e n m t) ↔ representations z ⊆ halting e n m t := by
  rw [badBoxes_spec]
  constructor
  · intro h p hp
    by_contra ho
    exact h ⟨p,ho,hp⟩
  · rintro h ⟨p,hp,hz⟩
    exact hp (h hz)

/-- Compactness of the full fiber puts every representation into the same
finite halting stage. This includes arbitrary e and n. -/
theorem unanimous_iff (e n m : ℕ) (z : Point) :
    (∃ t, z ∉ Cut.Boxes.union (badBoxes e n m t)) ↔
      ∀ p ∈ representations z, m ∈ numberedEval e p n := by
  constructor
  · rintro ⟨t,ht⟩ p hp
    exact (halting_union e n m p).mp ⟨t,(outside_iff e n m t z).mp ht hp⟩
  · intro h
    have cover : representations z ⊆ ⋃ t, halting e n m t := by
      intro p hp
      exact Set.mem_iUnion.mpr ((halting_union e n m p).mpr (h p hp))
    obtain ⟨F,hF⟩ := (representations_isCompact z).elim_finite_subcover
      (halting e n m) (halting_open e n m) cover
    refine ⟨F.sup id,(outside_iff e n m _ z).mpr ?_⟩
    intro p hp
    obtain ⟨t,ht,hpt⟩ := Set.mem_iUnion₂.mp (hF hp)
    exact halting_monotone e n m (Finset.le_sup ht) hpt

end CategoricalEssentialIncompleteness.V46.Miller.Unanimity.Stages
