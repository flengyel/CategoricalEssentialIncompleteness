/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveEquations

/-! # Formation and membership of the finite systems for primitive recursion

Each application has the function letter associated with its node in the
definition and an ordered list of terms as arguments. The two recursion
clauses belong to the system along with all equations for their auxiliaries.
-/

@[expose] public section
noncomputable section
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations

private def ValidTerm (a : ℕ) : Prop := 0<a ∧ isTerm a

private theorem valid_variable (i : ℕ) : ValidTerm (variableLetter i) := by
  refine ⟨?_,isTerm_variableLetter i⟩
  cases i with
  | zero => decide
  | succ i => exact KleeneSystemCodes.primeTupleFrom_positive _ _

private theorem valid_variables (start n : ℕ) : ∀ a∈variableLetters start n, ValidTerm a := by
  intro a h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact valid_variable _

private theorem valid_application (offset : ℕ) (p : List ℕ) (args : List ℕ)
    (ha : ∀ a∈args, ValidTerm a) : ValidTerm (application offset p args) :=
  ⟨KleeneSystemCodes.primeTupleFrom_positive _ _,isTerm_application _ args ha⟩

theorem compositionRow_equation (offset : ℕ) (p : List ℕ) (m n : ℕ) :
    isEquation (compositionRow offset p m n) := by
  apply (equation_iff _ _).mpr
  refine ⟨(valid_application offset p _ (valid_variables 0 m)).2,
    (valid_application offset (0::p) _ ?_).2⟩
  intro a h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact valid_application offset _ _ (valid_variables 0 m)

theorem recursionRows_equations (offset : ℕ) (p : List ℕ) (n : ℕ) :
    ∀ e∈recursionRows offset p n, isEquation e := by
  have hv := valid_variable 0
  have ha := valid_variables 1 n
  have hk : ∀ a∈variableLetter 0::variableLetters 1 n, ValidTerm a := List.forall_mem_cons.mpr ⟨hv,ha⟩
  have hp := valid_application offset p _ hk
  have hs : ValidTerm (fixedPair successorSymbol (variableLetter 0)) :=
    ⟨KleeneSystemCodes.primeTupleFrom_positive _ _,isTerm_successor _ hv.1 hv.2⟩
  have hz : ValidTerm zeroSymbol := ⟨by decide,isTerm_zero⟩
  intro e he
  simp only [recursionRows,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact (equation_iff _ _).mpr
      ⟨(valid_application offset p _ (List.forall_mem_cons.mpr ⟨hz,ha⟩)).2,
        (valid_application offset (0::p) _ ha).2⟩
  · exact (equation_iff _ _).mpr
      ⟨(valid_application offset p _ (List.forall_mem_cons.mpr ⟨hs,ha⟩)).2,
        (valid_application offset (1::p) _ (List.forall_mem_cons.mpr
          ⟨hv,List.forall_mem_cons.mpr ⟨hp,ha⟩⟩)).2⟩

theorem equations_wellFormed {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f)
    (offset : ℕ) (p : List ℕ) : ∀ e∈equations d offset p, isEquation e := by
  induction d generalizing p with
  | zero =>
    simpa only [equations,List.mem_singleton,forall_eq] using
      (equation_iff _ _).mpr ⟨(valid_application offset p [] (by simp)).2,isTerm_zero⟩
  | successor =>
    have hv := valid_variable 0
    simpa only [equations,List.mem_singleton,forall_eq] using
      (equation_iff _ _).mpr ⟨(valid_application offset p [variableLetter 0] (by simpa using hv)).2,
        isTerm_successor _ hv.1 hv.2⟩
  | @projection n i =>
    simpa only [equations,List.mem_singleton,forall_eq] using
      (equation_iff _ _).mpr ⟨(valid_application offset p _ (valid_variables 0 n)).2,isTerm_variableLetter i.val⟩
  | @composition m n f g outer inner ho hi =>
    intro e he
    simp only [equations,List.mem_append,List.mem_singleton] at he
    rcases he with (he | he) | rfl
    · exact ho _ e he
    · obtain ⟨rows,hrows,he⟩ := List.mem_flatten.mp he
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrows
      exact hi i _ e he
    · exact compositionRow_equation offset p m n
  | @recursion n f g base step hb hs =>
    intro e he
    simp only [equations,List.mem_append] at he
    rcases he with (he | he) | he
    · exact hb _ e he
    · exact hs _ e he
    · exact recursionRows_equations offset p n e he

theorem equation_pos_of_isEquation {e : ℕ} (h : isEquation e) : 0<e :=
  (KleeneSystemCodes.primeTupleFrom_positive 0 [eqSymbol,component 1 e,component 2 e]).trans_eq h.1.symm

theorem program_isSystem {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f)
    (offset : ℕ) (p : List ℕ) : isSystem (program d offset p) :=
  (system_iff _ (fun e h => equation_pos_of_isEquation (equations_wellFormed d offset p e h))).mpr
    ⟨equations_nonempty d offset p,equations_wellFormed d offset p⟩

theorem program_member {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f)
    (offset : ℕ) (p : List ℕ) {e : ℕ} (h : e∈equations d offset p) : systemMember (program d offset p) e := by
  refine ⟨program_isSystem d offset p,?_⟩
  rwa [program,entries_literal _ (fun a ha => equation_pos_of_isEquation (equations_wellFormed d offset p a ha))]

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations
