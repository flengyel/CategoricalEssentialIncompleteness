/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PartialFunctionFamilyMonomorphisms
public import CategoricalEssentialIncompleteness.SyntacticFamily

/-! # Coordinate injectivity in the family of countable arithmetic models -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.RestrictionCategory
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctionFamilies
open SyntacticModel
variable {T : ArithmeticTheory} {X Y : Family.{u} (ModelIndex T)}

example (p : X ⟶ Y) (hp : PartialMono p) (M : ModelIndex T) (x x' : X M) (y : Y M)
    (hx : y ∈ p M x) (hx' : y ∈ p M x') : x = x' := equal_of_partialMono_coordinate p hp M hx hx'

example (p : X ⟶ Y) (hp : PartialMono p) :
    ∃ s : Y ⟶ X, SectionOf p s ∧ ∀ (M : ModelIndex T) (x : X M) (y : Y M),
      x ∈ s M y ↔ y ∈ p M x := section_of_coordinate_inverses p hp

#print axioms selectPoint_total
#print axioms equal_of_partialMono_coordinate
#print axioms coordinate_section_graph
#print axioms section_of_coordinate_inverses
end CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctionFamilies
