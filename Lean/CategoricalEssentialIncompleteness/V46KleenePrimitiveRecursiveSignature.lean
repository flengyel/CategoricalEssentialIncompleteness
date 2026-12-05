/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrimitiveRecursiveAddresses
public import CategoricalEssentialIncompleteness.V46KleeneEquationSchemas
public import CategoricalEssentialIncompleteness.V46KleeneGuardAxiomSoundnessPA

/-! # A finite interpretation of the auxiliary functions

The meaning of a function at an address reads its stated number of operands
from the arithmetic argument vector, in order. The meaning then evaluates
the code of that node in the primitive-recursive definition. Dispatch at
every allocated letter selects this operation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoricalEssentialIncompleteness.V46.PrimitiveRecursiveTags
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations
open KleeneEquational.Arithmetic PrimeCoordinates PrimeCoordinates.FunctionTerms PrimeCoordinates.DeductionSoundness
open FiniteSignature GuardInterpretation
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance meaningISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

def argumentsFrom : ℕ → ℕ → M → List M
  | 0, _, _ => []
  | n+1, k, a => nth a (k:M) :: argumentsFrom n (k+1) a

theorem argumentsFrom_eq_ofFn (n k : ℕ) (a : M) :
    argumentsFrom n k a=List.ofFn (fun i : Fin n => nth a ((k+i.val:ℕ):M)) := by
  induction n generalizing k with
  | zero => simp [argumentsFrom]
  | succ n ih =>
    rw [argumentsFrom,List.ofFn_succ,ih]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 2
    funext i
    simp only [Nat.add_assoc,Nat.add_comm 1]

def argumentPackGraph : ℕ → ℕ → 𝚺₁.Semiformula M 2
  | 0, _ => .mkSigma “p a. p=0”
  | n+1, k =>
    let A : 𝚺₁.Semiformula M 2 := argumentPackGraph n (k+1)
    let N : 𝚺₁.Semiformula M 3 := nthDef.rew Rew.emb
    let P : 𝚺₀.Semiformula M 3 := pairDef.rew Rew.emb
    .mkSigma “p a. ∃ x t, !N.val x a !!k ∧ !A.val t a ∧ !P.val p x t”

private theorem argumentPackGraph_eval (n k : ℕ) (p a : M) :
    (argumentPackGraph n k).val.Eval ![p,a] id ↔ p=pack (argumentsFrom n k a) := by
  induction n generalizing k p with
  | zero => simp [argumentPackGraph,argumentsFrom,pack]
  | succ n ih => simp [argumentPackGraph,argumentsFrom,pack,ih,pair_defined.iff,numeral_eq_natCast_app]

def meaningFor (symbol : ℕ) (q : NodeProfile) : Meaning M where
  symbol := symbol
  arity := q.arity
  apply a := interpret q.code (pack (argumentsFrom q.arity 0 a))
  graph :=
    let A := argumentPackGraph (M := M) q.arity 0
    let C : 𝚺₁.Semiformula M 2 := q.code.graph.rew Rew.emb
    “o a. ∃ p, !A.val p a ∧ !C.val o p”
  defined o a := by simp [argumentPackGraph_eval]

def nodeMeaning {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f)
    (o : ℕ) (p r : List ℕ) : Meaning M := meaningFor (symbolAt o p r) (profile d r)

def helpers {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f)
    (o : ℕ) (p : List ℕ) : List (Meaning M) := (routes d).map (nodeMeaning d o p)

def Selects {n : ℕ} {f : List.Vector ℕ n → ℕ} (S : List (Meaning M)) (d : Definition f)
    (o : ℕ) (p : List ℕ) : Prop :=
  ∀ r∈routes d, ∀ a : M → M, dispatch S (symbolAt o p r:M) (↑((profile d r).arity+1:ℕ):M) a=
    (nodeMeaning d o p r).apply (slots (profile d r).arity a)

theorem helpers_selects {n : ℕ} {f : List.Vector ℕ n → ℕ} (d : Definition f)
    (o : ℕ) (p : List ℕ) : Selects (helpers (M := M) d o p) d o p := by
  intro r hr a
  have select (rs : List (List ℕ)) (h : r∈rs) :
      dispatch (rs.map (nodeMeaning (M := M) d o p)) (symbolAt o p r:M) (↑((profile d r).arity+1:ℕ):M) a=
        (nodeMeaning d o p r).apply (slots (profile d r).arity a) := by
    induction rs with
    | nil => simp at h
    | cons s rs ih =>
      by_cases he : r=s
      · subst s
        simp [dispatch,nodeMeaning,meaningFor]
      · have hcast : (symbolAt o p r:M)≠(symbolAt o p s:M) := by
          intro hsym
          have hn : symbolAt o p r=symbolAt o p s := by exact_mod_cast hsym
          exact he (symbolAt_injective o p hn)
        have h' := ih ((List.mem_cons.mp h).resolve_left he)
        simpa only [List.map_cons,dispatch,nodeMeaning,meaningFor,hcast,false_and,ite_false] using h'
  exact select _ hr

private theorem vector_snoc (xs : List M) (a : M) :
    vector (xs++[a])=concat (vector xs) a := by simp [vector]

theorem vector_length (xs : List M) : len (vector xs)=(xs.length:M) := by
  induction xs using List.reverseRecOn with
  | nil => simp [vector]
  | append_singleton xs a ih => rw [vector_snoc,len_concat,ih]; simp

theorem vector_coordinate (xs : List M) (i : ℕ) (hi : i<xs.length) :
    nth (vector xs) (i:M)=xs[i] := by
  induction xs using List.reverseRecOn with
  | nil => simp at hi
  | append_singleton xs a ih =>
    have he : i≤xs.length := by simpa using hi
    rw [vector_snoc]
    rcases he.lt_or_eq with h | rfl
    · have hh : (i:M)<len (vector xs) := by rw [vector_length]; exact_mod_cast h
      rw [concat_nth_lt _ _ hh,List.getElem_append_left h]
      exact ih h
    · rw [concat_nth_len' _ _ (vector_length xs)]
      simp

theorem argumentsFrom_vector (xs : List M) :
    argumentsFrom xs.length 0 (vector xs)=xs := by
  rw [argumentsFrom_eq_ofFn]
  apply List.ext_getElem
  · exact List.length_ofFn
  · intro i _ hi
    simpa only [List.getElem_ofFn,Nat.zero_add] using vector_coordinate xs i hi

theorem root_dispatch {n : ℕ} {f : List.Vector ℕ n → ℕ} {d : Definition f}
    {o : ℕ} {p : List ℕ} {S : List (Meaning M)} (h : Selects S d o p) (a : M → M) :
    dispatch S (functionAt o p:M) ((n+1:ℕ):M) a=
      value d (List.ofFn (fun i : Fin n => a ((i.val+1:ℕ):M))) := by
  have hr := h [] (root_mem_routes d) a
  simp only [nodeMeaning,symbolAt_root,profile_root,meaningFor,argumentsFrom_eq_ofFn,Nat.zero_add] at hr
  rw [hr]
  apply congrArg (fun v : List M => interpret (valueCode d) (pack v))
  apply congrArg List.ofFn
  funext i
  rw [slots_nth n a (i.val:M) (by exact_mod_cast i.isLt),Nat.cast_succ]

theorem call_value {n : ℕ} {f : List.Vector ℕ n → ℕ} {d : Definition f}
    {o : ℕ} {p : List ℕ} {S : List (Meaning M)} (h : Selects S d o p)
    (s : M) (args : List M) (ht : ∀ a∈args, term a) (hl : args.length=n) :
    (interpretation S).value s (app (functionAt o p:M) args)=
      value d (args.map ((interpretation S).value s)) := by
  have hsel (a : M → M) : dispatch S (functionAt o p:M) ((args.length+1:ℕ):M) a=
      (nodeMeaning d o p []).apply (slots args.length a) := by
    simpa only [hl,profile_root,symbolAt_root] using h [] (root_mem_routes d) a
  rw [value_at_letter S s _ (EquationSchemas.functionAt_letter o p) args ht _ hsel]
  have hv : (args.map ((interpretation S).value s)).length=n := by simpa using hl
  change interpret (profile d []).code (pack (argumentsFrom (profile d []).arity 0
    (vector (args.map ((interpretation S).value s)))))=_
  have packed := argumentsFrom_vector (args.map ((interpretation S).value s))
  rw [hv] at packed
  rw [profile_root]
  exact congrArg (fun xs : List M => interpret (valueCode d) (pack xs)) packed

theorem selects_child {n m : ℕ} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ m → ℕ}
    {d : Definition f} {e : Definition g} {o j : ℕ} {p : List ℕ} {S : List (Meaning M)}
    (h : Selects S d o p) (hm : ∀ r∈routes e, j::r∈routes d)
    (hp : ∀ r, profile d (j::r)=profile e r) : Selects S e o (j::p) := by
  intro r hr a
  simpa only [nodeMeaning,symbolAt_child,hp] using h (j::r) (hm r hr) a

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimitiveRecursiveEquations
