/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46FiniteSupportTests

/-! # Positive and negative support tests from Appendix A.7 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.FiniteSupportMembership

open FiniteSupportConsistency
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {P Q X W Z : D} (L : StableListAlgebra X) (E : DecidableVariables X)

private abbrev value {B C H : D} (f : B ⨯ C ⟶ H) (a : W ⟶ B) (b : W ⟶ C) : W ⟶ H :=
  prod.lift a b ≫ f

omit [FinitaryExtensive D] in
private theorem value_comp {A B C : D} (f : A ⨯ B ⟶ C) (k : Z ⟶ W)
    (a : W ⟶ A) (b : W ⟶ B) : k ≫ value f a b = value f (k ≫ a) (k ≫ b) := by
  simp only [value, prod.comp_lift_assoc]

private theorem comp_inf (k : Z ⟶ W) (a b : W ⟶ Two D) : k ≫ (a ⊓ b) = (k ≫ a) ⊓ (k ≫ b) :=
  Two.comp_binary k Bool.and a b

private theorem comp_top (k : Z ⟶ W) : k ≫ (⊤ : W ⟶ Two D) = ⊤ := Two.comp_constant k true

private theorem member_cons (x y : W ⟶ X) (s : W ⟶ L.algebra.carrier) :
    value (L.membership E) x (consList L y s) =
      value E.test x y ⊔ value (L.membership E) x s :=
  L.membership_cons_general E x y s

private theorem all_nil (f : P ⨯ X ⟶ Two D) (p : W ⟶ P) :
    value (allEntries L f) p (emptyList L W) = ⊤ := allEntries_nil L f p

private theorem all_cons (f : P ⨯ X ⟶ Two D) (p : W ⟶ P) (x : W ⟶ X)
    (s : W ⟶ L.algebra.carrier) : value (allEntries L f) p (consList L x s) =
      value f p x ⊓ value (allEntries L f) p s := allEntries_cons L f p x s

/-- A pointwise inequality of tests, stable under change of parameter, is
preserved by conjunction over any given list. -/
private theorem allEntries_mono (f : P ⨯ X ⟶ Two D) (g : Q ⨯ X ⟶ Two D)
    (p : W ⟶ P) (q : W ⟶ Q) (s : W ⟶ L.algebra.carrier)
    (h : ∀ {Z : D} (k : Z ⟶ W) (x : Z ⟶ X), value f (k ≫ p) x ≤ value g (k ≫ q) x) :
    value (allEntries L f) p s ≤ value (allEntries L g) q s := by
  let F {Y : D} (k : Y ⟶ W) (t : Y ⟶ L.algebra.carrier) :=
    value (allEntries L f) (k ≫ p) t
  let G {Y : D} (k : Y ⟶ W) (t : Y ⟶ L.algebra.carrier) :=
    value (allEntries L g) (k ≫ q) t
  have eqn : F (𝟙 W) s ⊓ G (𝟙 W) s = F (𝟙 W) s := by
    apply listEquationAt L (fun {_} k t => F k t ⊓ G k t) (fun {_} => F)
    · intros; simp only [F, G, comp_inf, value_comp, Category.assoc]
    · intros; simp only [F, value_comp, Category.assoc]
    · intros; simp only [F, G, all_nil, inf_idem]
    · intro Y k y t ih
      simp only [F, G, all_cons] at ih ⊢
      exact inf_eq_left.mpr (inf_le_inf (h k y) (inf_eq_left.mp ih))
  simpa only [F, G, Category.id_comp] using inf_eq_left.mp eqn

/-- Membership, written with the list before its tested entry. -/
def entryMembership : L.algebra.carrier ⨯ X ⟶ Two D :=
  prod.lift prod.snd prod.fst ≫ L.membership E

private theorem entry_value (s : W ⟶ L.algebra.carrier) (x : W ⟶ X) :
    value (entryMembership L E) s x = value (L.membership E) x s := by
  simp only [value, entryMembership, prod.comp_lift_assoc, prod.lift_snd, prod.lift_fst]

theorem all_members_self (s : W ⟶ L.algebra.carrier) :
    prod.lift s s ≫ allEntries L (entryMembership L E) = ⊤ := by
  change value _ s s = ⊤
  apply listEquationAt L (P := ⊤_ D)
      (fun {_} _ t => value (allEntries L (entryMembership L E)) t t)
      (fun {_} _ _ => ⊤) _ _ _ _ (terminal.from W) s
  · intros; exact value_comp _ _ _ _
  · intros; exact comp_top _
  · intros; exact all_nil L _ _
  · intro Y p y t ih
    rw [all_cons, entry_value, member_cons, show value E.test y y = ⊤ from (E.test_true_iff y y).mpr rfl]
    change (⊤ ⊔ _) ⊓ _ = _
    rw [top_sup_eq, top_inf_eq]
    apply top_unique
    rw [← ih]
    apply allEntries_mono L
    intro A k x
    rw [entry_value, entry_value]
    change _ ≤ value (L.membership E) x (k ≫ prod.lift y t ≫ L.algebra.cons)
    rw [prod.comp_lift_assoc]
    exact (member_cons L E x (k ≫ y) (k ≫ t)) ▸ le_sup_right

/-- A list containing every positive label passes its conjunction of membership tests. -/
theorem all_of_covers (s l : W ⟶ L.algebra.carrier)
    (h : ∀ {Z : D} (k : Z ⟶ W) (x : Z ⟶ X),
      prod.lift x (k ≫ s) ≫ L.membership E ≤ prod.lift x (k ≫ l) ≫ L.membership E) :
    prod.lift l s ≫ allEntries L (entryMembership L E) = ⊤ := by
  apply top_unique
  rw [← all_members_self L E s]
  apply allEntries_mono L
  intro Y k x
  rw [entry_value, entry_value]
  exact h k x

end CategoricalEssentialIncompleteness.V46.FiniteSupportMembership
