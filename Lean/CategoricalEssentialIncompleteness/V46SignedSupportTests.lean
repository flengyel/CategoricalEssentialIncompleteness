/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46FiniteSupportMembership

/-! # Valuation of the positive and negative supports in Appendix A.7 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.SignedSupportTests
open FiniteSupportConsistency FiniteSupportMembership
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {X A W : D} (L : StableListAlgebra X) (E : DecidableVariables X)
  (M : StableListAlgebra A) (m : A ⟶ X)
local notation "Ls" => L.algebra.carrier

def entry : Ls ⨯ A ⟶ Two D := prod.lift (prod.snd ≫ m) prod.fst ≫ L.membership E

@[simp] theorem entry_at (k : W ⟶ Ls) (x : W ⟶ A) :
    prod.lift k x ≫ entry L E m = prod.lift (x ≫ m) k ≫ L.membership E := by
  simp only [entry, prod.comp_lift_assoc, prod.lift_snd_assoc, prod.lift_fst]

def positive (k : W ⟶ Ls) (s : W ⟶ M.algebra.carrier) : W ⟶ Two D :=
  prod.lift k s ≫ allEntries M (entry L E m)

def negative (k : W ⟶ Ls) (s : W ⟶ M.algebra.carrier) : W ⟶ Two D :=
  prod.lift k s ≫ allEntries M (entry L E m)ᶜ

@[simp] theorem comp_positive {Y : D} (i : Y ⟶ W) (k : W ⟶ Ls) (s : W ⟶ M.algebra.carrier) :
    i ≫ positive L E M m k s = positive L E M m (i ≫ k) (i ≫ s) := by
  simp only [positive, prod.comp_lift_assoc]

@[simp] theorem comp_negative {Y : D} (i : Y ⟶ W) (k : W ⟶ Ls) (s : W ⟶ M.algebra.carrier) :
    i ≫ negative L E M m k s = negative L E M m (i ≫ k) (i ≫ s) := by
  simp only [negative, prod.comp_lift_assoc]

@[simp] theorem positive_nil (k : W ⟶ Ls) :
    positive L E M m k (terminal.from W ≫ M.algebra.nil) = ⊤ := allEntries_nil M _ k

@[simp] theorem negative_nil (k : W ⟶ Ls) :
    negative L E M m k (terminal.from W ≫ M.algebra.nil) = ⊤ := allEntries_nil M _ k

theorem positive_cons (k : W ⟶ Ls) (u : W ⟶ A) (s : W ⟶ M.algebra.carrier) :
    positive L E M m k (prod.lift u s ≫ M.algebra.cons) =
      (prod.lift (u ≫ m) k ≫ L.membership E) ⊓ positive L E M m k s := by
  rw [positive, allEntries_cons, entry_at]
  rfl

theorem negative_cons (k : W ⟶ Ls) (u : W ⟶ A) (s : W ⟶ M.algebra.carrier) :
    negative L E M m k (prod.lift u s ≫ M.algebra.cons) =
      (prod.lift (u ≫ m) k ≫ L.membership E)ᶜ ⊓ negative L E M m k s := by
  rw [negative, allEntries_cons, show prod.lift k u ≫ (entry L E m)ᶜ =
    (prod.lift k u ≫ entry L E m)ᶜ from Two.comp_unary _ Bool.not _, entry_at]
  rfl

@[simp] theorem positive_singleton (k : W ⟶ Ls) (u : W ⟶ A) :
    positive L E M m k (u ≫ M.singleton) = prod.lift (u ≫ m) k ≫ L.membership E := by
  simp only [StableListAlgebra.singleton, prod.comp_lift_assoc, Category.comp_id,
    terminal.comp_from_assoc, positive_cons, positive_nil, inf_top_eq]

@[simp] theorem negative_singleton (k : W ⟶ Ls) (u : W ⟶ A) :
    negative L E M m k (u ≫ M.singleton) = (prod.lift (u ≫ m) k ≫ L.membership E)ᶜ := by
  simp only [StableListAlgebra.singleton, prod.comp_lift_assoc, Category.comp_id,
    terminal.comp_from_assoc, negative_cons, negative_nil, inf_top_eq]

theorem positive_append (k : W ⟶ Ls) (s t : W ⟶ M.algebra.carrier) :
    positive L E M m k (prod.lift s t ≫ M.append) =
      positive L E M m k s ⊓ positive L E M m k t := allEntries_append M _ k s t

theorem negative_append (k : W ⟶ Ls) (s t : W ⟶ M.algebra.carrier) :
    negative L E M m k (prod.lift s t ≫ M.append) =
      negative L E M m k s ⊓ negative L E M m k t := allEntries_append M _ k s t

theorem positive_of_covers (k : W ⟶ Ls) (s : W ⟶ M.algebra.carrier)
    (h : ∀ {Y : D} (i : Y ⟶ W) (x : Y ⟶ X),
      prod.lift x (i ≫ s ≫ mapLabels M L m) ≫ L.membership E ≤
        prod.lift x (i ≫ k) ≫ L.membership E) :
    positive L E M m k s = ⊤ := by
  let u : Ls ⨯ M.algebra.carrier ⟶ Two D :=
    prod.map (𝟙 _) (mapLabels M L m) ≫ allEntries L (entryMembership L E)
  have eqn : allEntries M (entry L E m) = u := by
    apply parameterListEquation M
    · intro Y l
      simp [u, prod.lift_map_assoc]
    · intro Y l x t ih
      have eqHead : prod.lift l (x ≫ m) ≫ entryMembership L E =
        prod.lift (x ≫ m) l ≫ L.membership E := by
        simp [entryMembership, prod.comp_lift_assoc]
      simp only [u, prod.lift_map_assoc, Category.comp_id] at ih ⊢
      rw [allEntries_cons, entry_at, Category.assoc, mapLabels_cons,
        ← Category.assoc (prod.lift x t), prod.lift_map, allEntries_cons, eqHead, ih]
  change prod.lift k s ≫ allEntries M (entry L E m) = ⊤
  rw [eqn]
  simpa only [u, prod.lift_map_assoc, Category.comp_id] using
    all_of_covers L E (s ≫ mapLabels M L m) k h

theorem negative_of_excludes (k : W ⟶ Ls) (s : W ⟶ M.algebra.carrier)
    (h : ∀ {Y : D} (i : Y ⟶ W) (u : Y ⟶ A),
      prod.lift (u ≫ m) (i ≫ k) ≫ L.membership E = Two.constant Y false) :
    negative L E M m k s = ⊤ := by
  apply allEntries_of_universal
  intro Y i u
  rw [show prod.lift (i ≫ k) u ≫ (entry L E m)ᶜ = (prod.lift (i ≫ k) u ≫ entry L E m)ᶜ from
    Two.comp_unary _ Bool.not _, entry_at, h i u]
  exact compl_bot

end CategoricalEssentialIncompleteness.V46.SignedSupportTests
