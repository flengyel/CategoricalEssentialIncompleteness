/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneGroundRecursionInduction
public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveInstances
public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveSystems

/-! # Ground completeness of the finite systems for primitive recursion

Each fixed primitive-recursive definition determines a finite system of
Kleene equations. In every model of PA this system derives the value of the
function at every tuple of arguments. Labels on right sides are evaluated by
actual deductions in the same system. A larger system containing all the
defining clauses admits the same construction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations
open KleeneEquational.Arithmetic PrimeCoordinates PrimeCoordinates.FunctionTerms
open PrimeCoordinates.EquationSchemas PrimeCoordinates.GroundEquations

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem ground_deduction {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f) (o : ℕ) (z : M) :
    ∀ p : List ℕ, (∀ e∈equations d o p, memberAt z (e:M)) → ∀ xs : Fin n → M,
      Derivable z (numericalApplication (functionAt o p) (List.ofFn xs))
        (numeralValue (value d (List.ofFn xs))) := by
  induction d with
  | zero =>
    intro p hm xs
    simpa only [List.ofFn_zero,value_zero] using zero_instance o p (hm _ (by simp [equations]))
  | successor =>
    intro p hm xs
    have h : List.ofFn xs=[xs 0] := by rw [List.ofFn_succ,List.ofFn_zero]
    rw [h,value_successor]
    exact successor_instance o p (hm _ (by simp [equations])) _
  | projection i =>
    intro p hm xs
    rw [value_projection i _ (List.length_ofFn),List.getElem_ofFn]
    exact projection_instance o p i (hm _ (by simp [equations])) xs
  | @composition m n f g outer inner ho hi =>
    intro p hm xs
    have houter (e : ℕ) (he : e∈equations outer o (0::p)) : memberAt z (e:M) :=
      hm e (List.mem_append_left _ (List.mem_append_left _ he))
    have hinner (i : Fin n) (e : ℕ) (he : e∈equations (inner i) o ((i.val+1)::p)) : memberAt z (e:M) := by
      have hh : e∈(List.ofFn (fun j : Fin n => equations (inner j) o ((j.val+1)::p))).flatten :=
        List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,he⟩
      apply hm e
      simp only [equations,List.mem_append,List.mem_singleton]
      tauto
    let ys (i : Fin n) := value (inner i) (List.ofFn xs)
    let rs (i : Fin n) : Reduction z := reduction (functionAt_letter o ((i.val+1)::p)) (List.ofFn xs)
      (ys i) (hi i _ (hinner i) xs)
    have hinput : (List.ofFn rs).map Reduction.input=List.ofFn (fun i : Fin n =>
        numericalApplication (M := M) (functionAt o ((i.val+1)::p):M) (List.ofFn xs)) := by
      rw [List.map_ofFn]
      rfl
    have houtput : (List.ofFn rs).map Reduction.output=List.ofFn ys := by rw [List.map_ofFn]; rfl
    have hrow := composition_instance (m := m) (n := n) o p (hm _ (by simp [equations])) xs
    rw [value_composition]
    exact composition_deduction (functionAt_letter o (0::p))
      (numericalApplication_closed (functionAt_letter o p) _) (List.ofFn rs)
      (by simpa only [hinput] using hrow) (by simpa only [houtput] using ho (0::p) houter ys)
  | @recursion n f g base step hb hs =>
    intro p hm xs
    have hbase (e : ℕ) (he : e∈equations base o (0::p)) : memberAt z (e:M) :=
      hm e (List.mem_append_left _ (List.mem_append_left _ he))
    have hstep (e : ℕ) (he : e∈equations step o (1::p)) : memberAt z (e:M) :=
      hm e (List.mem_append_left _ (List.mem_append_right _ he))
    have hrows (e : ℕ) (he : e∈recursionRows o p n) : memberAt z (e:M) :=
      hm e (List.mem_append_right _ he)
    let params : Fin n → M := fun i => xs i.succ
    have hall (j : M) : HasGroundDeduction z (functionAt o p)
        (valueCode (.recursion base step)) (List.ofFn params) j := by
      apply ground_deduction_induction
      · change Derivable z _ (numeralValue (value (.recursion base step) (0::List.ofFn params)))
        rw [value_recursion_zero]
        exact replace_call (recursion_zero_instance o p hrows params) _ (hb (0::p) hbase params)
          (numericalApplication_closed (functionAt_letter o p) _)
          (numericalApplication_closed (functionAt_letter o (0::p)) _)
          (numericalApplication_numerical (functionAt_letter o (0::p)) _)
      · intro k ih
        let v := value (.recursion base step) (k::List.ofFn params)
        let previous : Reduction z := reduction (functionAt_letter o p) (k::List.ofFn params) v ih
        let stepArgs : Fin (n+2) → M := Fin.cases k (Fin.cases v params)
        have hargs : List.ofFn stepArgs=k::v::List.ofFn params := by
          simp only [stepArgs,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ]
        have hk := hs (1::p) hstep stepArgs
        rw [hargs] at hk
        change Derivable z _ (numeralValue (value (.recursion base step) ((k+1)::List.ofFn params)))
        rw [value_recursion_succ]
        exact recursion_successor_deduction (functionAt_letter o (1::p))
          (numericalApplication_closed (functionAt_letter o p) _) (List.ofFn params) previous
          (recursion_successor_instance o p hrows k params) hk
    rw [List.ofFn_succ]
    exact hall (xs 0)

theorem program_deduces {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f)
    (o : ℕ) (p : List ℕ) (xs : Fin n → M) :
    Derivable (program d o p:M) (numericalApplication (functionAt o p) (List.ofFn xs))
      (numeralValue (value d (List.ofFn xs))) :=
  ground_deduction d o _ p (fun _ he => member_cast (program_member d o p he)) xs

#print axioms exists_definition_of_primrec
#print axioms program_isSystem
#print axioms value_nat
#print axioms ground_deduction
#print axioms program_deduces

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations
