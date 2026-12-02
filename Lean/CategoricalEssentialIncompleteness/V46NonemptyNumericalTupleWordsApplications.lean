/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46NonemptyNumericalTupleWords

/-! # Applications of nonempty numerical words in each tuple dimension -/

@[expose] public section

noncomputable section
open Encodable
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.NumericalTuples

example (m : ℕ) :
    Function.Bijective (fun w : {v : List (Tuple m) // v≠[]} =>
      (⟨wordCode m w.val,wordCode_mem m w.val w.property⟩ : wordCodes m)) :=
  wordCode_bijective (m := m)

example (m : ℕ) (w : List (Tuple m)) (h : w≠[]) (i : ℕ) :
    wordEntry (wordCode m w) i = w[i]?.map (code m) :=
  wordEntry_code (m := m) (w := w) (h := h) (i := i)

end CategoricalEssentialIncompleteness.V46.NumericalTuples

open CategoricalEssentialIncompleteness.V46.NumericalTuples
#print axioms wordCode_computable
#print axioms wordCodes_recursive
#print axioms wordCode_bijective
#print axioms wordLength_computable
#print axioms wordEntry_computable
#print axioms wordLength_code
#print axioms wordEntry_code
#print axioms wordCodes_zero
#print axioms numericalWords_dimension
#print axioms mem_numericalWords
#print axioms wordCode_mem_numericalWords
#print axioms numericalWords_subset
