/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveRowTerms

/-! # Satisfaction of the finite systems for primitive recursion

Under an arbitrary assignment in a model of PA, each defining equation
expresses a value equation for its particular node. This holds for any
finite signature selecting those interpretations, including an extension by
fresh function letters.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations
open KleeneEquational.Arithmetic PrimeCoordinates PrimeCoordinates.FunctionTerms PrimeCoordinates.DeductionSoundness
open FiniteSignature
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem composition_satisfied {m n : ℕ} {f : List.Vector ℕ n → ℕ} {g : Fin n → List.Vector ℕ m → ℕ}
    {outer : Definition f} {inner : ∀i, Definition (g i)} {S : List (Meaning M)} {o : ℕ} {p : List ℕ}
    (h : Selects S (.composition outer inner) o p) (ho : Selects S outer o (0::p))
    (hi : ∀i, Selects S (inner i) o ((i.val+1)::p)) :
    satisfies (interpretation S) (compositionRow o p m n:M) := by
  let args := variableLetters 0 m
  let calls := List.ofFn (fun i : Fin n => application o ((i.val+1)::p) args)
  have hargs := raw_variables_are_terms 0 m
  have hlen : args.length=m := by simp [args,variableLetters]
  have hcalls (a : ℕ) (ha : a∈calls) : isTerm a := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact raw_application_is_term o _ args hargs
  change satisfies (interpretation S) (equation (application o p args) (application o (0::p) calls):M)
  rw [raw_eq_satisfied]
  intro s
  rw [raw_application_value h s args hargs hlen,
    raw_application_value ho s calls hcalls (by simp [calls]),value_composition]
  apply congrArg (value outer)
  rw [show calls=List.ofFn (fun i : Fin n => application o ((i.val+1)::p) args) by rfl,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact (raw_application_value (hi i) s args hargs hlen).symm

private theorem recursion_satisfied {n : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    {base : Definition f} {step : Definition g} {S : List (Meaning M)} {o : ℕ} {p : List ℕ}
    (h : Selects S (.recursion base step) o p) (hb : Selects S base o (0::p))
    (hs : Selects S step o (1::p)) (e : ℕ) (he : e∈recursionRows o p n) :
    satisfies (interpretation S) (e:M) := by
  let args := variableLetters 1 n
  let k := variableLetter 0
  let previous := application o p (k::args)
  have hargs := raw_variables_are_terms 1 n
  have hlen : args.length=n := by simp [args,variableLetters]
  have hk : isTerm k := isTerm_variableLetter 0
  have hkargs : ∀a∈k::args, isTerm a := List.forall_mem_cons.mpr ⟨hk,hargs⟩
  have hp : isTerm previous := raw_application_is_term o p _ hkargs
  have hsucc : isTerm (fixedPair successorSymbol k) := isTerm_successor _ (term_pos ((term_nat k).mpr hk)) hk
  change e∈[equation (application o p (zeroSymbol::args)) (application o (0::p) args),
    equation (application o p (fixedPair successorSymbol k::args)) (application o (1::p) (k::previous::args))] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · rw [raw_eq_satisfied]
    intro s
    rw [raw_application_value h s (zeroSymbol::args) (List.forall_mem_cons.mpr ⟨isTerm_zero,hargs⟩) (by simp [hlen]),
      raw_application_value hb s args hargs hlen,List.map_cons,raw_zero_value,value_recursion_zero]
  · rw [raw_eq_satisfied]
    intro s
    rw [raw_application_value h s (fixedPair successorSymbol k::args) (List.forall_mem_cons.mpr ⟨hsucc,hargs⟩) (by simp [hlen]),
      raw_application_value hs s (k::previous::args) (List.forall_mem_cons.mpr ⟨hk,List.forall_mem_cons.mpr ⟨hp,hargs⟩⟩)
        (by simp [hlen])]
    simp only [List.map_cons,k,raw_successor_variable_value,value_recursion_succ]
    have hprev : rawValue S s previous=value (.recursion base step) (rawValue S s k::args.map (rawValue S s)) := by
      simpa only [List.map_cons] using raw_application_value h s (k::args) hkargs (by simp [hlen])
    rw [hprev]

theorem equations_satisfied {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) (o : ℕ)
    (S : List (Meaning M)) : ∀ p, Selects S d o p → ∀e∈equations d o p, satisfies (interpretation S) (e:M) := by
  induction d with
  | zero =>
    intro p h e he
    simp only [equations,List.mem_singleton] at he
    subst e
    rw [raw_eq_satisfied]
    intro s
    rw [raw_application_value h s [] (by simp) rfl,value_zero,raw_zero_value]
  | successor =>
    intro p h e he
    simp only [equations,List.mem_singleton] at he
    subst e
    rw [raw_eq_satisfied]
    intro s
    rw [raw_application_value h s [variableLetter 0] (by simp [isTerm_variableLetter]) rfl,
      List.map_cons,value_successor,raw_successor_variable_value]
  | @projection n i =>
    intro p h e he
    simp only [equations,List.mem_singleton] at he
    subst e
    rw [raw_eq_satisfied]
    intro s
    rw [raw_application_value h s (variableLetters 0 n) (raw_variables_are_terms 0 n) (by simp [variableLetters]),
      value_projection i _ (by simp [variableLetters])]
    simp [variableLetters]
  | @composition m n f g outer inner ihOuter ihInner =>
    intro p h e he
    have ho := selects_child h (fun _ => outer_mem_routes outer inner) (profile_outer outer inner)
    have hi (i : Fin n) : Selects S (inner i) o ((i.val+1)::p) :=
      selects_child h (fun _ => inner_mem_routes outer inner i) (profile_inner outer inner i)
    simp only [equations,List.mem_append,List.mem_singleton] at he
    rcases he with (he | he) | rfl
    · exact ihOuter (0::p) ho e he
    · obtain ⟨es,hes,he⟩ := List.mem_flatten.mp he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hes
      exact ihInner i ((i.val+1)::p) (hi i) e he
    · exact composition_satisfied h ho hi
  | @recursion n f g base step ihBase ihStep =>
    intro p h e he
    have hb := selects_child h (fun _ => base_mem_routes base step) (profile_base base step)
    have hs := selects_child h (fun _ => step_mem_routes base step) (profile_step base step)
    simp only [equations,List.mem_append] at he
    rcases he with (he | he) | he
    · exact ihBase (0::p) hb e he
    · exact ihStep (1::p) hs e he
    · exact recursion_satisfied h hb hs e he

theorem rows_satisfied {n : ℕ} {f : List.Vector ℕ n → ℕ} {d : Definition f}
    {o : ℕ} {p : List ℕ} {S : List (Meaning M)} (h : Selects S d o p)
    {e : M} (hm : memberAt (program d o p:M) e) : satisfies (interpretation S) e := by
  obtain ⟨a,ha,rfl⟩ := program_members d o p hm
  exact equations_satisfied d o S p h a ha

theorem helper_rows_satisfied {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) (o : ℕ)
    (p : List ℕ) {e : M} (hm : memberAt (program d o p:M) e) :
    satisfies (interpretation (helpers d o p)) e := rows_satisfied (helpers_selects d o p) hm

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations
