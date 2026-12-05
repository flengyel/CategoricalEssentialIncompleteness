/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46NumericalTupleProducts

/-! # Applications of products and parity coproducts on numerical tuples -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.NumericalTuples

open CategoricalEssentialIncompleteness.LocalConnectedness.EnumerableCarriers
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

example (X Y : Object) (x : Point X) :
    ((parityInl X Y).toFun x).val = 2 * code X.dimension x.val :=
  parityInl_value (X := X) (Y := Y) (x := x)

example (X Y : Object) (y : Point Y) :
    ((parityInr X Y).toFun y).val = 2 * code Y.dimension y.val + 1 :=
  parityInr_value (X := X) (Y := Y) (y := y)

end
end CategoricalEssentialIncompleteness.V46.NumericalTuples

open CategoricalEssentialIncompleteness.V46.NumericalTuples
#print axioms computable_concatenate
#print axioms concatenatePoints
#print axioms concatenateMaps
#print axioms concatenatedIsProduct
#print axioms parity_even_mem
#print axioms parity_odd_mem
#print axioms parityInl_value
#print axioms parityInr_value
#print axioms parityDesc
#print axioms parityIsCoproduct
