/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerUniformHaltingStages
public import CategoricalEssentialIncompleteness.V46MillerStrictRationalCuts

/-! # Searching finite dyadic box inequalities for unanimous outputs

A finite prefix certifies exclusion from a box when a real coordinate lies
strictly beyond one of its rational endpoints. A finite list of exclusions
can use a common prefix, including the empty prefix for the empty list. -/

@[expose] public section
noncomputable section
open Set Encodable Denumerable

namespace CategoricalEssentialIncompleteness.V46.Miller.Unanimity.Stages

open OracleProgram Cut

def endpoint (lower : Bool) (b : Boxes.BoxCode) (i : ℕ) : ℕ :=
  Dyadic.outputIndex (if lower then Boxes.lowerCode b.1 b.2 i else Boxes.upperCode b.1 b.2 i)

private theorem endpoint_computable (lower : Bool) : Computable₂ (endpoint lower) := by
  have hn : Primrec (fun a : Boxes.BoxCode × ℕ => Boxes.rowNumeral a.1.2 a.1.1 a.2 a.1.1) :=
    Boxes.rowNumeral_primrec.comp (Primrec.pair
      (Primrec.pair (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.fst.comp Primrec.fst))
  cases lower with
  | false => exact (Dyadic.outputIndex_primrec.comp (Primrec.pair
      (Primrec.succ.comp hn) (Primrec.fst.comp Primrec.fst))).to_comp.to₂
  | true => exact (Dyadic.outputIndex_primrec.comp (Primrec.pair
      hn (Primrec.fst.comp Primrec.fst))).to_comp.to₂

/-- Search all constrained coordinates for a strict violation by the named point. -/
def violates (b : Boxes.BoxCode) (s : List ℕ) : Prop :=
  ∃ i < b.1, StrictRational.tableCertificate true ((i,endpoint true b i),s) ∨
    StrictRational.tableCertificate false ((i,endpoint false b i),s)

theorem violates_re : REPred (Function.uncurry violates) := by
  let A := (Boxes.BoxCode × List ℕ) × ℕ
  have hside (q : Bool) : REPred (fun a : A =>
      StrictRational.tableCertificate q ((a.2,endpoint q a.1.1 a.2),a.1.2)) :=
    REPred.comp (Computable.pair (Computable.pair Computable.snd
      ((endpoint_computable q).comp (Computable.fst.comp Computable.fst) Computable.snd))
      (Computable.snd.comp Computable.fst)) (StrictRational.tableCertificate_re q)
  have hr : REPred (fun a : A => a.2 < a.1.1.1) :=
    (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).computablePred.to_re
  exact (hr.and ((hside true).or (hside false))).projection

theorem violates_mono (b : Boxes.BoxCode) {s s' : List ℕ} (h : s <+: s') :
    violates b s → violates b s' := by
  rintro ⟨i,hi,hs⟩
  exact ⟨i,hi,hs.imp (StrictRational.tableCertificate_mono true _ _ h)
    (StrictRational.tableCertificate_mono false _ _ h)⟩

private theorem lower_iff (p : Bits) (b : Boxes.BoxCode) (i : ℕ) :
    (rho p i : ℝ) < Dyadic.value (Boxes.lowerCode b.1 b.2 i) ↔
    ∃ k, StrictRational.tableCertificate true ((i,endpoint true b i),numericalPrefix p k) := by
  rw [← StrictRational.tableCertificate_prefix_iff]
  change _ ↔ (rho p i : ℝ) < (Rationals.q (Dyadic.outputIndex (Boxes.lowerCode b.1 b.2 i)) : ℝ)
  rw [Dyadic.outputIndex_value]

private theorem upper_iff (p : Bits) (b : Boxes.BoxCode) (i : ℕ) :
    Dyadic.value (Boxes.upperCode b.1 b.2 i) < (rho p i : ℝ) ↔
    ∃ k, StrictRational.tableCertificate false ((i,endpoint false b i),numericalPrefix p k) := by
  rw [← StrictRational.tableCertificate_prefix_iff]
  change _ ↔ (Rationals.q (Dyadic.outputIndex (Boxes.upperCode b.1 b.2 i)) : ℝ) < (rho p i : ℝ)
  rw [Dyadic.outputIndex_value]

theorem outside_box (p : Bits) (b : Boxes.BoxCode) :
    rho p ∉ Boxes.box b.1 b.2 ↔ ∃ k, violates b (numericalPrefix p k) := by
  classical
  change (¬ ∀ i < b.1, _ ∧ _) ↔ _
  push Not
  constructor
  · rintro ⟨i,hi,h⟩
    by_cases hl : Dyadic.value (Boxes.lowerCode b.1 b.2 i) ≤ (rho p i : ℝ)
    · obtain ⟨k,hk⟩ := (upper_iff p b i).mp (h hl)
      exact ⟨k,i,hi,Or.inr hk⟩
    · obtain ⟨k,hk⟩ := (lower_iff p b i).mp (lt_of_not_ge hl)
      exact ⟨k,i,hi,Or.inl hk⟩
  · rintro ⟨k,i,hi,h⟩
    refine ⟨i,hi,?_⟩
    intro hl
    obtain h | h := h
    · exact False.elim ((not_lt_of_ge hl) ((lower_iff p b i).mpr ⟨k,h⟩))
    · exact (upper_iff p b i).mpr ⟨k,h⟩

/-- One finite prefix certifies simultaneous exclusion from the entire list. -/
def allViolated (L : List Boxes.BoxCode) (s : List ℕ) : Prop := ∀ b ∈ L, violates b s

theorem allViolated_re : REPred (Function.uncurry allViolated) := by
  have pack : Computable (fun t : List Boxes.BoxCode × List ℕ => t.1.map (fun b => (b,t.2))) :=
    (Primrec.list_map Primrec.fst (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to_comp
  exact (REPred.comp pack (FiniteSemidecision.listAll_re violates_re)).of_eq
    (fun t => by
      constructor
      · intro h b hb
        exact h (b,t.2) (List.mem_map.mpr ⟨b,hb,rfl⟩)
      · intro h u hu
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
        exact h b hb)

theorem empty_test (s : List ℕ) : allViolated [] s := by simp [allViolated]

theorem outside_list (p : Bits) (L : List Boxes.BoxCode) :
    rho p ∉ Boxes.union L ↔ ∃ k, allViolated L (numericalPrefix p k) := by
  classical
  change (¬ ∃ b ∈ L, rho p ∈ Boxes.box b.1 b.2) ↔ _
  push Not
  constructor
  · intro h
    induction L with
    | nil => exact ⟨0,empty_test _⟩
    | cons b L ih =>
      obtain ⟨k,hk⟩ := (outside_box p b).mp (h b (List.mem_cons_self ..))
      obtain ⟨j,hj⟩ := ih (fun c hc => h c (List.mem_cons_of_mem b hc))
      refine ⟨max k j,?_⟩
      intro c hc
      obtain rfl | hL := List.mem_cons.mp hc
      · exact violates_mono _ (numericalPrefix_le p (le_max_left ..)) hk
      · exact violates_mono c (numericalPrefix_le p (le_max_right ..)) (hj c hL)
  · rintro ⟨k,hk⟩ b hb
    exact (outside_box p b).mpr ⟨k, hk b hb⟩

theorem stage_test (p : Bits) (e n m t : ℕ) :
    rho p ∉ Boxes.union (badBoxes e n m t) ↔
      ∃ k, allViolated (badBoxes e n m t) (numericalPrefix p k) :=
  outside_list p _

/-- A bounded word certifies that one complete stage excludes its represented point. -/
def accepted (u : Word) (en : ℕ × ℕ) (m : ℕ) : Prop :=
  ∃ t, allViolated (badBoxes en.1 en.2 m t) (u.map Fin.val)

theorem accepted_re : REPred (fun a : (Word × (ℕ × ℕ)) × ℕ => accepted a.1.1 a.1.2 a.2) := by
  let A := ((Word × (ℕ × ℕ)) × ℕ) × ℕ
  have hen : Computable (fun a : A => a.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hm : Computable (fun a : A => a.1.2) := Computable.snd.comp Computable.fst
  have hb := badBoxes_computable.comp (Computable.pair (Computable.pair hen hm) Computable.snd)
  have hs : Computable (fun u : Word => u.map Fin.val) :=
    (Primrec.list_map Primrec.id (Primrec.fin_val.comp Primrec.snd).to₂).to_comp
  have hu : Computable (fun a : A => a.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  exact (REPred.comp (Computable.pair hb (hs.comp hu)) allViolated_re).projection

theorem accepted_mono {u v : Word} (h : u <+: v) (en : ℕ × ℕ) (m : ℕ) :
    accepted u en m → accepted v en m := by
  rintro ⟨t,ht⟩
  exact ⟨t,fun c hc => violates_mono c (h.map Fin.val) (ht c hc)⟩

theorem accepted_unique (u : Word) (en : ℕ × ℕ) (m m' : ℕ)
    (hm : accepted u en m) (hm' : accepted u en m') : m = m' := by
  let p := extend u
  have hu : numericalPrefix p u.length = u.map Fin.val :=
    congrArg (List.map Fin.val) (prefix_extend u)
  have sound (v : ℕ) (hv : accepted u en v) :
      Unanimous (rho p) en v := by
    obtain ⟨t,ht⟩ := hv
    exact (unanimous_iff en.1 en.2 v (rho p)).mp
      ⟨t,(stage_test p en.1 en.2 v t).mpr ⟨u.length,hu.symm ▸ ht⟩⟩
  exact unanimous_unique _ en m m' (sound m hm) (sound m' hm')

/-- The ordinary table program dovetails stage tests for every candidate output.
Its oracle compilation uses one index for all represented points. -/
theorem exists_box_search :
    ∃ d : ℕ, ∀ z : Point, ∀ p ∈ representations z, ∀ e n m : ℕ,
      m ∈ numberedEval d p (Nat.pair e n) ↔
      ∀ q ∈ representations z, m ∈ numberedEval e q n := by
  obtain ⟨G,hG,hgraph⟩ := FiniteSemidecision.functional_graph accepted_re
    (fun a m m' => accepted_unique a.1 a.2 m m')
  let F : List ℕ × ℕ → Part ℕ := fun a => G (normalizeWord a.1, Nat.unpair a.2)
  have hF : Partrec F := hG.comp (Computable.pair
    (normalizeWord_primrec.to_comp.comp Computable.fst) (Computable.unpair.comp Computable.snd))
  have monotone : LocalConnectedness.OracleComputation.MonotoneValues F := by
    intro l l' h x m hm
    apply (hgraph _ m).mpr
    exact accepted_mono (normalizeWord_prefix l l' h) _ m ((hgraph _ m).mp hm)
  obtain ⟨d,hd⟩ := exists_uniform_index F hF monotone
  refine ⟨d,?_⟩
  intro z p hp e n m
  have hρ : rho p = z := hp
  rw [← hρ, ← unanimous_iff, hd]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨t,ht⟩ := (hgraph _ m).mp hk
    refine ⟨t,(stage_test p e n m t).mpr ⟨k,?_⟩⟩
    simpa only [Nat.unpair_pair, numericalPrefix, normalizeWord_numericalPrefix] using ht
  · rintro ⟨t,ht⟩
    obtain ⟨k,hk⟩ := (stage_test p e n m t).mp ht
    refine ⟨k,(hgraph _ m).mpr ⟨t,?_⟩⟩
    simpa only [Nat.unpair_pair, numericalPrefix, normalizeWord_numericalPrefix] using hk

end CategoricalEssentialIncompleteness.V46.Miller.Unanimity.Stages
