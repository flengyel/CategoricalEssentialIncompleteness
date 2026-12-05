/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46DerivationTreeMatching
public import Mathlib.Computability.Primrec.List

/-! # Shape and postorder traversal of the numerical trees of Lemma 6.8

The traversal is empty for an invalid tree. A valid tree contributes the
ordered traversals of its children followed by the original node code. Two
occurrences of the same subtree each contribute their own list of nodes. -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes
open TupleCoding
namespace Traversal
open ExponentialPairing (first second)

def arity (d : ℕ) := first d.pred
def label (d : ℕ) := first (second d.pred)
def payload (d : ℕ) := second (second d.pred)

def entries : ℕ → ℕ → List ℕ
  | 0, _ => []
  | 1, t => [t]
  | n+2, t => first t :: entries (n+1) (second t)

theorem entries_primrec (n : ℕ) : Primrec (entries n) := by
  induction n with
  | zero => exact Primrec.const []
  | succ n ih =>
    cases n with
    | zero => exact Primrec.list_cons.comp .id (.const [])
    | succ m =>
      exact Primrec.list_cons.comp ExponentialPairing.first_primrec (ih.comp ExponentialPairing.second_primrec)

theorem entries_tuple (n : ℕ) (f : Fin n → ℕ) : entries n (tuple .exponential .right n f) = List.ofFn f := by
  induction n with
  | zero => simp [entries]
  | succ n ih =>
    cases n with
    | zero => simp [entries,tuple,pack,List.ofFn_succ]
    | succ m =>
      change first (ExponentialPairing.code _ _) :: entries _ (second (ExponentialPairing.code _ _)) = _
      rw [ExponentialPairing.first_code,ExponentialPairing.second_code,List.ofFn_succ]
      congr 1
      exact ih (Fin.tail f)

private theorem projection_le (u : ℕ) : first u ≤ u ∧ second u ≤ u := by
  have h := ExponentialPairing.code_bounds (first u) (second u)
  rw [ExponentialPairing.code_first_second] at h
  constructor
  · rcases Arithmetic.le_def.mp h.1 with he | ht
    · exact Nat.le_of_eq he
    · exact Nat.le_of_lt ht
  · rcases Arithmetic.le_def.mp h.2 with he | ht
    · exact Nat.le_of_eq he
    · exact Nat.le_of_lt ht

theorem entry_le (n t a : ℕ) (h : a ∈ entries n t) : a ≤ t := by
  induction n generalizing t a with
  | zero => simp [entries] at h
  | succ n ih =>
    cases n with
    | zero => exact Nat.le_of_eq (by simpa [entries] using h)
    | succ m =>
      rcases List.mem_cons.mp h with rfl | h
      · exact (projection_le t).1
      · exact (ih _ _ h).trans (projection_le t).2

def boundedEntries : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n+1, i, t => if i=n+1 then entries (n+1) t else boundedEntries n i t

theorem boundedEntries_eq {n i : ℕ} (hi : i ≤ n) (t : ℕ) : boundedEntries n i t = entries i t := by
  induction n with
  | zero => obtain rfl : i=0 := Nat.eq_zero_of_le_zero hi; rfl
  | succ n ih =>
    by_cases he : i=n+1
    · subst i; simp [boundedEntries]
    · simp [boundedEntries,he,ih (by omega)]

theorem boundedEntries_primrec (n : ℕ) : Primrec₂ (boundedEntries n) := by
  induction n with
  | zero => exact (Primrec.const []).to₂
  | succ n ih =>
    exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const (n+1)))
      ((entries_primrec _).comp Primrec.snd) ih

def children (N d : ℕ) := if d=0 then [] else boundedEntries N (arity d) (payload d)
def LocalShape (N d : ℕ) : Prop := d ≠ 0 ∧ arity d ≤ N ∧ (arity d ≠ 0 ∨ payload d = 0)

instance (N d : ℕ) : Decidable (LocalShape N d) := by unfold LocalShape; infer_instance

theorem children_primrec (N : ℕ) : Primrec (children N) := by
  exact Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const [])
    ((boundedEntries_primrec N).comp (ExponentialPairing.first_primrec.comp Primrec.pred)
      (ExponentialPairing.second_primrec.comp (ExponentialPairing.second_primrec.comp Primrec.pred)))

theorem localShape_primrec (N : ℕ) : PrimrecPred (LocalShape N) := by
  have ha : Primrec arity := ExponentialPairing.first_primrec.comp Primrec.pred
  have hp : Primrec payload := ExponentialPairing.second_primrec.comp (ExponentialPairing.second_primrec.comp Primrec.pred)
  exact ((Primrec.eq.comp Primrec.id (Primrec.const 0)).not).and
    ((Primrec.nat_le.comp ha (Primrec.const N)).and (((Primrec.eq.comp ha (Primrec.const 0)).not).or
      (Primrec.eq.comp hp (Primrec.const 0))))

theorem child_lt (N d a : ℕ) (h : a ∈ children N d) : a < d := by
  cases d with
  | zero => simp [children] at h
  | succ d =>
    simp only [children,Nat.succ_ne_zero,ite_false] at h
    have bound (n i t : ℕ) (hi : a ∈ boundedEntries n i t) : a ≤ t := by
      induction n with
      | zero => simp [boundedEntries] at hi
      | succ n ih =>
        by_cases he : i=n+1
        · exact entry_le _ _ _ (by simpa [boundedEntries,he] using hi)
        · exact ih (by simpa [boundedEntries,he] using hi)
    exact Nat.lt_succ_of_le ((bound _ _ _ h).trans (((projection_le (second d)).2).trans (projection_le d).2))

def finish (N d : ℕ) (parts : List (List ℕ)) : List ℕ :=
  if LocalShape N d ∧ [] ∉ parts then parts.flatten ++ [d] else []

def visit (N d : ℕ) : List ℕ :=
  finish N d ((children N d).attach.map fun c => visit N c.val)
termination_by d
decreasing_by exact child_lt N d _ c.property

theorem visit_eq (N d : ℕ) : visit N d = finish N d ((children N d).map (visit N)) := by
  rw [visit]
  simp

theorem visit_primrec (N : ℕ) : Primrec (visit N) := by
  have hep : PrimrecPred fun x : ℕ × List (List ℕ) => [] ∉ x.2 := by
    have hn : PrimrecPred fun a : List ℕ => a ≠ [] := (Primrec.eq.comp Primrec.id (Primrec.const [])).not
    apply ((hn.forall_mem_list).comp Primrec.snd).of_eq
    intro x
    exact ⟨fun h h0 => h [] h0 rfl, fun h t ht he => h (he ▸ ht)⟩
  have hb : Primrec₂ (finish N) := Primrec.ite (((localShape_primrec N).comp Primrec.fst).and hep)
    (Primrec.list_concat.comp (Primrec.list_flatten.comp Primrec.snd) Primrec.fst) (Primrec.const [])
  apply Primrec.nat_omega_rec' (visit N) (m := id) Primrec.id (children_primrec N) (Primrec.option_some.comp₂ hb)
  · exact child_lt N
  · intro d
    rw [← visit_eq]

theorem node_nat (i r : ℕ) (x : Fin i → ℕ) : node i r x =
    Nat.succ (ExponentialPairing.code i (ExponentialPairing.code r (tuple .exponential .right i x))) := by
  rw [node,show (ORingStructure.numeral i : ℕ) = i by simp]
  rfl

theorem localShape_node {N i : ℕ} (hi : i ≤ N) (r : ℕ) (x : Fin i → ℕ) :
    LocalShape N (node i r x) := by
  rw [node_nat]
  simp only [LocalShape,arity,payload,Nat.pred_succ,ExponentialPairing.first_code,ExponentialPairing.second_code]
  refine ⟨Nat.succ_ne_zero _,hi,?_⟩
  by_cases ei : i=0
  · subst i
    exact Or.inr rfl
  · exact Or.inl ei

theorem children_node {N i : ℕ} (hi : i ≤ N) (r : ℕ) (x : Fin i → ℕ) :
    children N (node i r x) = List.ofFn x := by
  rw [node_nat]
  simp only [children,arity,payload,Nat.succ_ne_zero,ite_false,Nat.pred_succ,
    ExponentialPairing.first_code,ExponentialPairing.second_code,boundedEntries_eq hi,entries_tuple]

/-- Each occurrence contributes one entry. The last entry of a successful
traversal is the root itself. -/
theorem visit_node {N i : ℕ} (hi : i ≤ N) (r : ℕ) (x : Fin i → ℕ) :
    visit N (node i r x) =
      if [] ∉ (List.ofFn x).map (visit N) then
        ((List.ofFn x).map (visit N)).flatten ++ [node i r x] else [] := by
  rw [visit_eq,children_node hi]
  simp [finish,localShape_node hi]

theorem visit_node_nonempty {N i : ℕ} (hi : i ≤ N) (r : ℕ) (x : Fin i → ℕ) :
    visit N (node i r x) ≠ [] ↔ ∀ k, visit N (x k) ≠ [] := by
  rw [visit_node hi]
  simp

end Traversal
end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes
