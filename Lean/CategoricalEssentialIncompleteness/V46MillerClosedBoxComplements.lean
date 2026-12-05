/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerCutDyadicBoxes

/-! # Finite unions of open rational boxes in the Hilbert cube

Each face excludes one coordinate of a closed dyadic box. Choosing one
violated face from each box in a finite list expresses the complement of
their union as a finite union of open boxes, as used in Section 9.2. -/

@[expose] public section
noncomputable section
open Set
namespace CategoricalEssentialIncompleteness.V46.Miller.Cut.Boxes

/-- A coordinate, a direction, and the dyadic bound for a strict inequality. -/
abbrev Face := (ℕ × Bool) × Dyadic.Code

def openFace (f : Face) : Set Point :=
  if f.1.2 then {z | (z f.1.1 : ℝ) < Dyadic.value f.2}
    else {z | Dyadic.value f.2 < (z f.1.1 : ℝ)}

theorem face_rational (f : Face) : ∃ q : ℚ, (q : ℝ) = Dyadic.value f.2 :=
  ⟨Rationals.q (Dyadic.outputIndex f.2), Dyadic.outputIndex_value f.2⟩

theorem face_open (f : Face) : IsOpen (openFace f) := by
  unfold openFace
  split
  · exact isOpen_lt (continuous_subtype_val.comp (continuous_apply _)) continuous_const
  · exact isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_apply _))

def faces (b : BoxCode) : List Face := (List.range b.1).flatMap (fun i =>
  [((i,true),lowerCode b.1 b.2 i),((i,false),upperCode b.1 b.2 i)])

theorem faces_primrec : Primrec faces := by
  let A := BoxCode × ℕ
  have hcoord : Primrec (fun a : A => a.1.1) := Primrec.fst.comp Primrec.fst
  have hn : Primrec (fun a : A => rowNumeral a.1.2 a.1.1 a.2 a.1.1) :=
    rowNumeral_primrec.comp (Primrec.pair (Primrec.pair
      (Primrec.pair (Primrec.snd.comp Primrec.fst) hcoord) Primrec.snd) hcoord)
  have hlow : Primrec (fun a : A => lowerCode a.1.1 a.1.2 a.2) := Primrec.pair hn hcoord
  have hhi : Primrec (fun a : A => upperCode a.1.1 a.1.2 a.2) := Primrec.pair (Primrec.succ.comp hn) hcoord
  have hf (q : Bool) : Primrec (fun a : A => (a.2,q)) := Primrec.pair Primrec.snd (Primrec.const q)
  exact Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst)
    (Primrec.list_cons.comp (Primrec.pair (hf true) hlow) (Primrec.list_cons.comp
      (Primrec.pair (hf false) hhi) (Primrec.const []))).to₂

theorem outside_closed_box (b : BoxCode) (z : Point) :
    z ∉ box b.1 b.2 ↔ ∃ f ∈ faces b, z ∈ openFace f := by
  classical
  change (¬ ∀ i < b.1, _ ∧ _) ↔ _
  push Not
  constructor
  · rintro ⟨i,hi,h⟩
    by_cases hlo : Dyadic.value (lowerCode b.1 b.2 i) ≤ (z i : ℝ)
    · exact ⟨((i,false),upperCode b.1 b.2 i),
        List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩,h hlo⟩
    · exact ⟨((i,true),lowerCode b.1 b.2 i),
        List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩,lt_of_not_ge hlo⟩
  · rintro ⟨f,hf,hz⟩
    obtain ⟨i,hi,hf⟩ := List.mem_flatMap.mp hf
    obtain h | h := List.mem_cons.mp hf
    · subst f
      exact ⟨i,List.mem_range.mp hi,fun hl => False.elim ((not_lt_of_ge hl) hz)⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨i,List.mem_range.mp hi,fun _ => hz⟩

/-- A finite conjunction of strict rational coordinate inequalities. -/
def openBox (R : List Face) : Set Point := {z | ∀ f ∈ R, z ∈ openFace f}

theorem openBox_isOpen (R : List Face) : IsOpen (openBox R) := by
  induction R with
  | nil => simp [openBox]
  | cons f R ih =>
    have eq : openBox (f::R) = openFace f ∩ openBox R := by
      ext z
      change (∀ v ∈ f::R, z ∈ openFace v) ↔ z ∈ openFace f ∧ ∀ v ∈ R, z ∈ openFace v
      simp only [List.mem_cons,forall_eq_or_imp]
    rw [eq]
    exact (face_open f).inter ih

def extendBoxes (b : BoxCode) (rs : List (List Face)) : List (List Face) :=
  (faces b).flatMap (fun f => rs.map (fun r => f::r))

/-- Distribute the finite intersections of face unions. The complement of
an empty closed-box list is represented by the unconstrained open box. -/
def openBoxes (L : List BoxCode) : List (List Face) := L.foldr extendBoxes [[]]

theorem openBoxes_primrec : Primrec openBoxes := by
  have he : Primrec₂ extendBoxes := by
    exact (Primrec.list_flatMap (faces_primrec.comp Primrec.fst)
      (Primrec.list_map (Primrec.snd.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂
  exact Primrec.list_foldr Primrec.id (Primrec.const [[]])
    (he.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

theorem finite_open_union (L : List BoxCode) (z : Point) :
    z ∉ union L ↔ ∃ R ∈ openBoxes L, z ∈ openBox R := by
  induction L with
  | nil => simp [union,openBoxes,openBox]
  | cons b L ih =>
    have rem : z ∉ union (b::L) ↔ z ∉ box b.1 b.2 ∧ z ∉ union L := by
      change (¬ ∃ c ∈ b::L, z ∈ box c.1 c.2) ↔ (z ∉ box b.1 b.2 ∧ ¬ ∃ c ∈ L, z ∈ box c.1 c.2)
      simp only [List.mem_cons,exists_eq_or_imp,not_or]
    rw [rem,outside_closed_box,ih]
    constructor
    · rintro ⟨⟨f,hf,hz⟩,⟨R,hR,hw⟩⟩
      refine ⟨f::R, List.mem_flatMap.mpr ⟨f,hf,List.mem_map.mpr ⟨R,hR,rfl⟩⟩,?_⟩
      intro v hv
      obtain rfl | h := List.mem_cons.mp hv
      · exact hz
      · exact hw v h
    · rintro ⟨R,hR,hw⟩
      obtain ⟨f,hf,h⟩ := List.mem_flatMap.mp hR
      obtain ⟨S,hS,rfl⟩ := List.mem_map.mp h
      exact ⟨⟨f,hf,hw f (List.mem_cons_self ..)⟩,⟨S,hS,fun v hv => hw v (List.mem_cons_of_mem f hv)⟩⟩

end CategoricalEssentialIncompleteness.V46.Miller.Cut.Boxes
