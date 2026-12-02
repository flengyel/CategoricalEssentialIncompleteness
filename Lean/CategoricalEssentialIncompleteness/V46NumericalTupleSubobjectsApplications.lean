/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46NumericalTupleSubobjects

/-! # Applications of equalizers, images and composable pairs of numerical tuples -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoricalEssentialIncompleteness.LocalConnectedness
open CategoricalEssentialIncompleteness.LocalConnectedness.EnumerableCarriers
namespace CategoricalEssentialIncompleteness.V46.NumericalTuples

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

example {X Y : Object} (f : X ⟶ Y) :
    tupleImageQuotient f ≫ tupleImageInclusion f = f :=
  tupleImage_factor (f := f)

noncomputable section

example {X Y Z : Carrier} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    n ∈ (compositeDomain f g).support ↔ ∃ w, w ∈ val f n ∧ (val g w).Dom :=
  compositeDomain_iff (f := f) (g := g) (n := n)

end
end CategoricalEssentialIncompleteness.V46.NumericalTuples

open CategoricalEssentialIncompleteness.V46.NumericalTuples
#print axioms equalizerSupport_enumerable
#print axioms tupleEqualizerIsLimit
#print axioms imageSupport_enumerable
#print axioms split_of_surjective
#print axioms tupleImageIsImage
#print axioms factors_on_fibers
#print axioms compositeDomain_iff
#print axioms domainGraphIso
#print axioms composablePairs_value
