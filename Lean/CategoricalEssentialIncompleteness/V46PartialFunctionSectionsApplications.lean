/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PartialFunctionSections

/-! # Applications of sections and converse graphs of partial functions -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.RestrictionCategory
namespace CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions

universe u

example {X Y : Pfn.{u}} (p : X ⟶ Y) (hp : PartialMono p) :
    (∀ (x : X) (y : Y), x ∈ chosenSection p y ↔ y ∈ p x) ∧
      ∀ s : Y ⟶ X, SectionOf p s → chosenSection p = s :=
  inverse_graph_of_partialMono (p := p) (hp := hp)

end CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions

#print axioms CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions.section_iff_selects_preimages
#print axioms CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions.equal_inputs_of_partialMono
#print axioms CategoricalEssentialIncompleteness.LocalConnectedness.PartialFunctions.inverse_graph_of_partialMono
