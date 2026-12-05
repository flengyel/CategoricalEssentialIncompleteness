/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerClosedBoxComplements

/-! # Applications of finite unions of open rational boxes in the Hilbert cube -/

@[expose] public section

noncomputable section
open Set
namespace CategoricalEssentialIncompleteness.V46.Miller.Cut.Boxes

example (L : List BoxCode) (z : Point) :
    z ∉ union L ↔ ∃ R ∈ openBoxes L, z ∈ openBox R :=
  finite_open_union (L := L) (z := z)

end CategoricalEssentialIncompleteness.V46.Miller.Cut.Boxes

open CategoricalEssentialIncompleteness.V46.Miller.Cut.Boxes
#print axioms face_rational
#print axioms face_open
#print axioms faces_primrec
#print axioms outside_closed_box
#print axioms openBox_isOpen
#print axioms openBoxes_primrec
#print axioms finite_open_union
