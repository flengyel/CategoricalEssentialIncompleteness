/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneFunctionTermsPA

/-! # Numeral instances of a fixed finite equation

The initial assignment sends each variable index to its own letter.
Instantiating the first `n` variables gives the prescribed numerals and
leaves all later variables available. This includes variables occurring
only on the right side of an equation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.FunctionTerms
open KleeneEquational.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance finiteInstancesISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

theorem symbol_cast (b k n : ℕ) : Rules.symbolValue (b:M) (k:M) (n:M)=((indexedSymbol b k n:ℕ):M) := by
  induction n with
  | zero => simp [indexedSymbol]
  | succ n ih =>
    change Rules.symbolValue (b:M) (k:M) ((n+1:ℕ):M)=((fixedPair k (indexedSymbol b k n):ℕ):M)
    rw [Nat.cast_succ,Rules.symbolValue_succ,ih,fixedPair_value,Nat.cast_mul]
    exact congrArg₂ (fun a b : M => a*b)
      (by simpa only [Nat.cast_ofNat] using power_cast (M := M) 2 k)
      (by simpa only [Nat.cast_ofNat] using power_cast (M := M) 3 (indexedSymbol b k n))

theorem letter_cast (b n : ℕ) : letter b ((indexedSymbol b 27 n:ℕ):M) := by
  refine ⟨(n:M),?_,?_⟩
  · exact_mod_cast indexedSymbol_lower b 27 n
  · simpa only [Nat.cast_ofNat] using (symbol_cast (M := M) b 27 n).symm

def var (i : ℕ) : M := (variableLetter i : M)

theorem var_letter (i : ℕ) : letter 25 (var i : M) := letter_cast 25 i
theorem var_term (i : ℕ) : term (var i : M) := (term_iff _).mpr (.inr (.inl (var_letter i)))

theorem var_injective : Function.Injective (var (M := M)) := by
  intro i j h
  change (variableLetter i:M)=(variableLetter j:M) at h
  have hh : variableLetter i=variableLetter j := by exact_mod_cast h
  exact (indexedSymbol_increasing _ _).injective hh

theorem equation_ok {l r : M} (hl : term l) (hr : term r) : equationOK (equationNumber l r) :=
  ⟨by rw [equation_left,equation_right],by rwa [equation_left],by rwa [equation_right]⟩

theorem substitution_equation (v t l r : M) (hv : letter 25 v) (ht : term t) (hl : term l) (hr : term r) :
    substitutionValue v t (equationNumber l r)=equationNumber (substitutionValue v t l) (substitutionValue v t r) := by
  let c := substitutionValue v t (equationNumber l r)
  have he := equation_ok hl hr
  have hh : coordinate 0 (equationNumber l r)=15 := equation_head _ _
  have hlen := equation_length (term_pos hl) (term_pos hr)
  have hc : compoundInput (equationNumber l r) :=
    ⟨.inr he,by rw [hlen]; norm_num,by rw [hlen,primeProduct_three hh]; exact he.1,by rw [hh]; norm_num⟩
  have hsub : substitutes c (equationNumber l r) t v := ⟨ht,hv,.inr he,rfl⟩
  have h := ((substitutes_compound_iff c _ t v ht hv hc).mp hsub).2.2
  have h1 := h 1 (by rw [hlen]; norm_num) (by norm_num)
  have h2 := h 2 (by rw [hlen]; norm_num) (by norm_num)
  rw [equation_left] at h1
  rw [equation_right] at h2
  exact (substituted_equationNumber he hsub).symm.trans (congrArg₂ equationNumber h1 h2)

def assignment (values : ℕ → M) (n i : ℕ) : M := if i<n then numeralValue (values i) else var i

theorem assignment_term (values : ℕ → M) (n i : ℕ) : term (assignment values n i) := by
  unfold assignment
  split
  · exact GroundSection.numeral_term _
  · exact var_term _

theorem assignment_succ (values : ℕ → M) (n i : ℕ) :
    substitutionValue (var n) (numeralValue (values n)) (assignment values n i)=assignment values (n+1) i := by
  rcases Nat.lt_trichotomy i n with h | h | h
  · rw [assignment,ite_eq_left h,assignment,ite_eq_left (Nat.lt_succ_of_lt h)]
    exact IdentitySystem.substitution_numeral _ _ _ (var_letter n) (GroundSection.numeral_term _)
  · subst i
    rw [assignment,ite_eq_right (Nat.lt_irrefl _),assignment,ite_eq_left (Nat.lt_succ_self n),substitutionValue_self]
  · rw [assignment,ite_eq_right (Nat.not_lt_of_ge h.le),assignment,ite_eq_right (Nat.not_lt_of_ge h)]
    exact substitutionValue_atom _ _ _ (fun he => h.ne' (var_injective he)) (.inr (var_letter i))

def provesNumber (z c : M) : Prop := ∃ w, derives z w ∧ coordinate 0 w=c

theorem proves_member {z c : M} (h : memberAt z c) : provesNumber z c :=
  ⟨power 2 c,(derives_iff z _).mpr (.inl ((isInitial_power z c).mpr h)),coordinate_zero_power _⟩

theorem proves_instances (z : M) (B : (ℕ → M) → M)
    (hm : memberAt z (B var))
    (hs : ∀ (v : ℕ → M), (∀ i, term (v i)) → ∀ a t : M, letter 25 a → term t →
      substitutionValue a t (B v)=B (fun i => substitutionValue a t (v i)))
    (values : ℕ → M) (n : ℕ) : provesNumber z (B (assignment values n)) := by
  induction n with
  | zero =>
    have h : assignment values 0=var := by funext i; simp [assignment]
    rw [h]
    exact proves_member hm
  | succ n ih =>
    obtain ⟨p,hp,hr⟩ := ih
    have hi := InstantiatedDeductions.instantiateProof_correct hp (var_letter n) (values n)
    have hh : (fun i => substitutionValue (var n) (numeralValue (values n)) (assignment values n i))=
        assignment values (n+1) := funext (assignment_succ values n)
    obtain ⟨hp',hr'⟩ := hi
    refine ⟨_,hp',?_⟩
    rw [hr',hr,hs _ (assignment_term values n) _ _ (var_letter n) (GroundSection.numeral_term _),hh]

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.FunctionTerms
