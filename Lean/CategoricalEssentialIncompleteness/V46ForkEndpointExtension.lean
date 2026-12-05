/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ForkUndecidedAtoms

/-! # Consistent extensions at one propositional endpoint -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace CategoricalEssentialIncompleteness.LocalConnectedness.EffectiveFork

variable {X : Object}

/-- Enlarging the target of a transition preserves closure of an idempotent family. -/
theorem closed_of_le {A B : EnumerableCarriers.Carrier} (h : A ⟶ B)
    {a : Idem A} {b c : Idem B} (hc : Closed h a b) (hbc : b ≤ c) : Closed h a c :=
  fun x y hx hy => (EnumerableCarriers.support_le_iff b c).mp hbc (hc x y hx hy)

/-- The left component is replaced by a larger c.e. domain. -/
def enlargeLeft (t : Idem X) (u : Idem X.left) (h : leftIdem t ≤ u) : Idem X :=
  identityOn (centerIdem t) u (rightIdem t)
    (closed_of_le _ (closed_left t) h) (closed_right t)

/-- The right component is replaced by a larger c.e. domain. -/
def enlargeRight (t : Idem X) (u : Idem X.right) (h : rightIdem t ≤ u) : Idem X :=
  identityOn (centerIdem t) (leftIdem t) u
    (closed_left t) (closed_of_le _ (closed_right t) h)

theorem enlargeLeft_components (t : Idem X) (u : Idem X.left) (h : leftIdem t ≤ u) :
    centerIdem (enlargeLeft t u h) = centerIdem t ∧ leftIdem (enlargeLeft t u h) = u ∧
    rightIdem (enlargeLeft t u h) = rightIdem t ∧ t ≤ enlargeLeft t u h :=
  ⟨rfl,rfl,rfl,(idem_le_iff _ _).mpr ⟨le_rfl,h,le_rfl⟩⟩

theorem enlargeRight_components (t : Idem X) (u : Idem X.right) (h : rightIdem t ≤ u) :
    centerIdem (enlargeRight t u h) = centerIdem t ∧ rightIdem (enlargeRight t u h) = u ∧
    leftIdem (enlargeRight t u h) = leftIdem t ∧ t ≤ enlargeRight t u h :=
  ⟨rfl,rfl,rfl,(idem_le_iff _ _).mpr ⟨le_rfl,le_rfl,h⟩⟩

theorem enlargeLeft_consistent (n : X ⟶ X) (t : Idem X) (u : Idem X.left) (h : leftIdem t ≤ u)
    (ht : t ⊓ Idem.pull n t = ⊥) (hu : u ⊓ Idem.pull n.left u = ⊥) :
    enlargeLeft t u h ⊓ Idem.pull n (enlargeLeft t u h) = ⊥ :=
  by
    apply idem_ext
    · have hcomp := congrArg centerIdem ht
      exact hcomp
    · exact hu
    · have hcomp := congrArg rightIdem ht
      exact hcomp

theorem enlargeRight_consistent (n : X ⟶ X) (t : Idem X) (u : Idem X.right) (h : rightIdem t ≤ u)
    (ht : t ⊓ Idem.pull n t = ⊥) (hu : u ⊓ Idem.pull n.right u = ⊥) :
    enlargeRight t u h ⊓ Idem.pull n (enlargeRight t u h) = ⊥ :=
  by
    apply idem_ext
    · have hcomp := congrArg centerIdem ht
      exact hcomp
    · have hcomp := congrArg leftIdem ht
      exact hcomp
    · exact hu

end CategoricalEssentialIncompleteness.LocalConnectedness.EffectiveFork

namespace CategoricalEssentialIncompleteness.LocalConnectedness.ForkSyntax
open EffectiveFork

/-- A consistent c.e. enlargement at one chosen endpoint extends to a consistent family. -/
theorem consistentFamilyAtEndpoint (i : Bool) (t : Idem S) (u : Idem natCarrier)
    (he : endpointTheory i t ≤ u) (ht : t ⊓ Idem.pull nu t = ⊥)
    (hu : u ⊓ Idem.pull (natArrow negCode negCode_computable) u = ⊥) :
    ∃ v : Idem S, t ≤ v ∧ v ⊓ Idem.pull nu v = ⊥ ∧
      centerIdem v = centerIdem t ∧ endpointTheory i v = u ∧
      endpointTheory (!i) v = endpointTheory (!i) t := by
  cases i
  · exact ⟨enlargeRight t u he,(enlargeRight_components t u he).2.2.2,
      enlargeRight_consistent nu t u he ht hu,rfl,rfl,rfl⟩
  · exact ⟨enlargeLeft t u he,(enlargeLeft_components t u he).2.2.2,
      enlargeLeft_consistent nu t u he ht hu,rfl,rfl,rfl⟩

open CategoricalEssentialIncompleteness.V46.ForkAxiomClosure
open EnumerableCarriers (support)

/-- A c.e. propositional axiom set is represented at its chosen endpoint by its theorem domain. -/
theorem familyAtAxiomExtension (i : Bool) (A : Set ℕ) (hA : REPred (· ∈ A))
    (hext : support (endpointTheory i categoricalTheory) ⊆ theoremCodes A)
    (hc : ∀ p : Formula, ¬(Derives A p ∧ Derives A (.neg p))) :
    ∃ v : Idem S, categoricalTheory ≤ v ∧ v ⊓ Idem.pull nu v = ⊥ ∧
      centerIdem v = centerIdem categoricalTheory ∧
      support (endpointTheory i v) = theoremCodes A ∧
      endpointTheory (!i) v = endpointTheory (!i) categoricalTheory := by
  let t : Idem natCarrier := EnumerableCarriers.relativeIdem (theoremCodes A)
    (theoremCodes_re A hA) (fun _ _ => Set.mem_univ _)
  have hs : support t = theoremCodes A := EnumerableCarriers.support_relativeIdem _ _ _
  have ht : endpointTheory i categoricalTheory ≤ t :=
    (EnumerableCarriers.support_le_iff _ _).mpr (hs ▸ hext)
  have hcons : t ⊓ Idem.pull (natArrow negCode negCode_computable) t = ⊥ := by
    apply EnumerableCarriers.support_injective
    ext k
    simp only [EnumerableCarriers.support_inf, EnumerableCarriers.support_pull,
      EnumerableCarriers.support_bot, hs, Set.mem_inter_iff, Set.mem_ofPred_eq,
      mem_natArrow, exists_eq_left, Set.mem_empty_iff_false, iff_false]
    simpa only [theoremCodes, Set.mem_ofPred_eq, decode_negCode] using hc (Formula.decode k)
  obtain ⟨v,hv,hvc,hv0,hvi,hvj⟩ := consistentFamilyAtEndpoint i categoricalTheory t ht
    categoricalTheory_consistent hcons
  exact ⟨v,hv,hvc,hv0,(congrArg support hvi).trans hs,hvj⟩

/-- The componentwise extension gives a label whose two signed atoms have no derivations. -/
theorem axiomExtension_undecided_via_family (i : Bool) (A : Set ℕ) (hA : REPred (· ∈ A))
    (hext : support (endpointTheory i categoricalTheory) ⊆ theoremCodes A)
    (hc : ∀ p : Formula, ¬(Derives A p ∧ Derives A (.neg p))) :
    ∃ k : ℕ, ¬Derives A (.atom k) ∧ ¬Derives A (.neg (.atom k)) := by
  obtain ⟨v,hv,hvc,_,hs,_⟩ := familyAtAxiomExtension i A hA hext hc
  obtain ⟨k,hp,hn⟩ := exists_undecided_atom i v hv hvc
  rw [hs] at hp hn
  exact ⟨k, by simpa only [theoremCodes,Set.mem_ofPred_eq,decode_atomCode] using hp,
    by simpa only [theoremCodes,Set.mem_ofPred_eq,decode_negCode,decode_atomCode] using hn⟩

end CategoricalEssentialIncompleteness.LocalConnectedness.ForkSyntax
