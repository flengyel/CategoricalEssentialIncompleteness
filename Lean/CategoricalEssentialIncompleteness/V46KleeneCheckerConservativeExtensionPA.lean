/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneReverseAdapterSoundnessPA
public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveEquations

/-! # Extending the arithmetic interpretation of the checker

A node of the primitive-recursive definition has a symbol numbered above
the reserved offset. Three new symbols below this offset leave every such
node available at its old address. The principal checker symbol is shared
between the two systems. On its four arguments the old interpretation
agrees with the bounded test used by the witness gate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionSoundness
namespace GuardInterpretation
open FiniteSignature KleeneEquational.PrimitiveRecursiveEquations

theorem address_ne_reserved (o k : ℕ) (p : List ℕ) (hk : k<o) :
    functionAt o p≠functionLetter k := by
  intro he
  have h : o+Encodable.encode p=k := (indexedSymbol_increasing functionSymbol subscriptSymbol).injective he
  omega

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance checkerExtensionISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

/-- At the root the checker program and the witness gate use the same
four-argument test on every tuple from the model. -/
theorem checker_dispatch_eq (c : ℕ) (helpers : List (Meaning M))
    (hcheck : ∀ a : M → M, WitnessGuard.checkGraph.val.Evalb ![
      dispatch helpers (functionLetter c:M) 5 a,a 1,a 2,a 3,a 4]) (a : M → M) :
    dispatch helpers (functionLetter c:M) 5 a=(check (M := M) (functionLetter c)).apply (slots 4 a) := by
  have h0 := slots_nth 4 a (0:M) (by norm_num)
  have h1 := slots_nth 4 a (1:M) (by norm_num)
  have h2 := slots_nth 4 a (2:M) (by norm_num)
  have h3 := slots_nth 4 a (3:M) (by norm_num)
  norm_num at h0 h1 h2 h3
  apply (WitnessGuard.check_unique (a 1) (a 2) (a 3) (a 4)).unique (hcheck a)
  simpa only [h0,h1,h2,h3] using check_value (functionLetter c) (slots 4 a)

/-- The three outside symbols are fresh. At the one shared symbol the two
interpretations agree on its declared arity. -/
theorem extension_dispatch (p g c f h : ℕ) (d i l : M) (helpers : List (Meaning M))
    (hp : h≠functionLetter p) (hg : h≠functionLetter g) (hf : h≠functionLetter f)
    (hcheck : ∀ a : M → M, dispatch helpers (functionLetter c:M) 5 a =
      (check (M := M) (functionLetter c)).apply (slots 4 a)) (a : M → M) :
    dispatch (adapterSignature p g c f d i helpers) (h:M) l a=dispatch helpers (h:M) l a := by
  have hp' : (h:M)≠(functionLetter p:M) := by exact_mod_cast hp
  have hg' : (h:M)≠(functionLetter g:M) := by exact_mod_cast hg
  have hf' : (h:M)≠(functionLetter f:M) := by exact_mod_cast hf
  change (if (h:M)=(functionLetter p:M) ∧ l=((2+1:ℕ):M) then _ else
    if (h:M)=(functionLetter g:M) ∧ l=((4+1:ℕ):M) then _ else
    if (h:M)=(functionLetter c:M) ∧ l=((4+1:ℕ):M) then _ else
    if (h:M)=(functionLetter f:M) ∧ l=((1+1:ℕ):M) then _ else _) = _
  rw [ite_eq_right (fun h => hp' h.1),ite_eq_right (fun h => hg' h.1)]
  by_cases hc : (h:M)=(functionLetter c:M) ∧ l=((4+1:ℕ):M)
  · rw [ite_eq_left hc,hc.1,hc.2]
    exact (hcheck a).symm
  · rw [ite_eq_right hc,ite_eq_right (fun h => hf' h.1)]

/-- Every address of the checker definition retains its value at every
model length, including addresses that do not occur in a given equation. -/
theorem addressed_dispatch (o p g c f : ℕ) (path : List ℕ) (hp : p<o) (hg : g<o) (hf : f<o)
    (d i l : M) (helpers : List (Meaning M))
    (hcheck : ∀ a : M → M, WitnessGuard.checkGraph.val.Evalb ![
      dispatch helpers (functionLetter c:M) 5 a,a 1,a 2,a 3,a 4]) (a : M → M) :
    dispatch (adapterSignature p g c f d i helpers) (functionAt o path:M) l a =
      dispatch helpers (functionAt o path:M) l a :=
  extension_dispatch p g c f (functionAt o path) d i l helpers
    (address_ne_reserved o p path hp) (address_ne_reserved o g path hg) (address_ne_reserved o f path hf)
    (checker_dispatch_eq c helpers hcheck) a

/-- With offset three, the initial three function symbols are available for
the binary chief, the guard and the unary principal equation. -/
theorem addressed_dispatch_three (path : List ℕ) (d i l : M) (helpers : List (Meaning M))
    (hcheck : ∀ a : M → M, WitnessGuard.checkGraph.val.Evalb ![
      dispatch helpers (functionAt 3 []:M) 5 a,a 1,a 2,a 3,a 4]) (a : M → M) :
    dispatch (adapterSignature 0 1 (3+Encodable.encode ([]:List ℕ)) 2 d i helpers)
      (functionAt 3 path:M) l a = dispatch helpers (functionAt 3 path:M) l a :=
  addressed_dispatch 3 0 1 (3+Encodable.encode ([]:List ℕ)) 2 path (by decide) (by decide) (by decide)
    d i l helpers hcheck a

end Models
end GuardInterpretation
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionSoundness
