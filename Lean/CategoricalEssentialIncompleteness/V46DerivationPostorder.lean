/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module
public import CategoricalEssentialIncompleteness.V46DerivationTraversalArithmetic

/-! # Occurrence vectors of recursive trees

PA proves the ordered concatenation equation for every internal tree code.
A positive result has a unique root arity and label and supplies one traversal
for each of its ordered children. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
open TupleCoding SyntacticSyntax.Words
open scoped Classical
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def raw (a r t : M) : M := ExponentialPairing.code a (ExponentialPairing.code r t) + 1

private theorem split_code (a b : M) :
    Pairing.exponential.split (ExponentialPairing.code a b) = (a,b) := Pairing.split_join .exponential a b

@[simp] theorem tag_raw (w a r t : M) : tag.eval w (raw a r t) = a := by
  simp only [tag,Expression.eval,raw,add_tsub_cancel_right,split_code]

@[simp] theorem label_raw (w a r t : M) : nodeLabel.eval w (raw a r t) = r := by
  simp only [nodeLabel,Expression.eval,raw,add_tsub_cancel_right,split_code]

@[simp] theorem payload_raw (w a r t : M) : nodePayload.eval w (raw a r t) = t := by
  simp only [nodePayload,Expression.eval,raw,add_tsub_cancel_right,split_code]

def joinVectors : (n : ℕ) → (Fin n → M) → M
  | 0,_ => 0
  | n+1,x => append (x 0) (joinVectors n (Fin.tail x))

theorem joinExpressions_eval (n : ℕ) (q : Fin n → Expression) (w d : M) :
    (joinExpressions n q).eval w d = joinVectors n (fun k => (q k).eval w d) := by
  induction n with
  | zero => simp [joinExpressions,joinVectors,Expression.eval]
  | succ n ih => simp only [joinExpressions,joinVectors,Expression.eval,ih]; rfl

theorem checkChildren_eval (e : Expression) (n : ℕ) (q : Fin n → Expression) (w d : M) :
    (checkChildren e n q).eval w d = if ∀ k, (q k).eval w d ≠ 0 then e.eval w d else 0 := by
  induction n with
  | zero => simp [checkChildren]
  | succ n ih =>
    have nz : (ORingStructure.numeral 0 : M) = 0 := by simp
    simp only [checkChildren,Expression.eval,ih,nz]
    by_cases h : (q 0).eval w d = 0
    · simp [h,Fin.forall_fin_succ]
    · simp [h,Fin.forall_fin_succ,Fin.tail]

private theorem unpack_eval (n : ℕ) (e : Expression) (w d : M) (k : Fin (n+1)) :
    (TupleCoding.unpack Expression.first Expression.second .right n e k).eval w d =
      TupleCoding.coordinates .exponential .right n (e.eval w d) k := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    induction k using Fin.cases <;> simp [TupleCoding.coordinates,TupleCoding.unpack,Expression.eval,ih]

theorem coordinates_node (i : ℕ) (r w : M) (x : Fin i → M) (k : Fin i) :
    (coordinates i k).eval w (node i r x) = x k := by
  cases i with
  | zero => exact k.elim0
  | succ n =>
    change (TupleCoding.unpack Expression.first Expression.second .right n nodePayload k).eval w
        (raw _ r (tuple .exponential .right (n+1) x)) = _
    rw [unpack_eval,payload_raw]
    exact congrFun (coordinates_pack .exponential .right n x) k

theorem among_eval (B : ℕ → Expression) {i N : ℕ} (hi : i ≤ N) (w d : M)
    (ht : tag.eval w d = ORingStructure.numeral i) :
    (among B N).eval w d = (B i).eval w d := by
  induction N with
  | zero => obtain rfl : i=0 := Nat.eq_zero_of_le_zero hi; simp [among,Expression.eval,ht]
  | succ N ih =>
    by_cases e : i=N+1
    · subst i; simp [among,Expression.eval,ht]
    · have hne : (ORingStructure.numeral i : M) ≠ ORingStructure.numeral (N+1) := by
        intro h
        exact e (Arithmetic.nat_cast_inj.mp (by simpa only [Arithmetic.numeral_eq_natCast] using h))
      simp [among,Expression.eval,ht,hne,ih (by omega)]

theorem among_nonzero (B : ℕ → Expression) (N : ℕ) (w d : M) (h : (among B N).eval w d ≠ 0) :
    ∃ i : Fin (N+1), tag.eval w d = ORingStructure.numeral i.val ∧ (B i.val).eval w d ≠ 0 := by
  induction N with
  | zero =>
    by_cases he : tag.eval w d = 0
    · exact ⟨0,by simpa using he,by simpa [among,Expression.eval,he] using h⟩
    · simp [among,Expression.eval,he] at h
  | succ N ih =>
    by_cases he : tag.eval w d = ORingStructure.numeral (N+1)
    · exact ⟨Fin.last _,he,by simpa [among,Expression.eval,he] using h⟩
    · obtain ⟨i,ht,hb⟩ := ih (by simpa [among,Expression.eval,he] using h)
      exact ⟨i.castSucc,ht,hb⟩

theorem concat_ne_zero (a b : M) : concat a b ≠ 0 := by
  intro h
  have e := congrArg len h
  simp at e

theorem occurrence_node {i N : ℕ} (hi : i ≤ N) (r : M) (x : Fin i → M) :
    occurrenceVector N (node i r x) =
      if ∀ k, occurrenceVector N (x k) ≠ 0 then
        concat (joinVectors i (fun k => occurrenceVector N (x k))) (node i r x) else 0 := by
  let d := node i r x
  let w := table N d
  have hd : d ≠ 0 := ne_of_gt (by simp [d,node])
  have ht : tag.eval w d = ORingStructure.numeral i := tag_raw _ _ _ _
  have hc (k : Fin i) : (childExpression i k).eval w d = occurrenceVector N (x k) := by
    change nth w ((coordinates i k).eval w (node i r x)) = _
    rw [coordinates_node,table_lookup N _ _ (child_lt_node i r x k)]
  have he (n : ℕ) (q : Fin n → Expression) : (Expression.snoc (joinExpressions n q) .input).eval w d =
      concat (joinVectors n (fun k => (q k).eval w d)) d := by rw [Expression.eval,joinExpressions_eval]; rfl
  change (step N).eval w d = _
  have nz : (ORingStructure.numeral 0 : M) = 0 := by simp
  simp only [step,Expression.eval,nz,hd,ite_false,among_eval _ hi _ _ ht]
  cases i with
  | zero =>
    have ht0 : nodePayload.eval w d = 0 := payload_raw _ _ _ _
    simp [branch,Expression.eval,ht0,outputExpression,joinExpressions,joinVectors]
    rfl
  | succ n =>
    change (checkChildren (outputExpression (n+1)) (n+1) (childExpression (n+1))).eval w d = _
    rw [checkChildren_eval]
    simp only [hc,outputExpression,he]
    rfl

@[simp] theorem occurrence_zero (N : ℕ) : occurrenceVector N (0 : M) = 0 := by
  simp [occurrenceVector,step,Expression.eval]

theorem occurrence_cases (N : ℕ) {d : M} (hd : occurrenceVector N d ≠ 0) :
    ∃ (i : Fin (N+1)) (r : M) (x : Fin i.val → M), d = node i.val r x := by
  rcases zero_or_succ d with rfl | ⟨u,rfl⟩
  · simp at hd
  obtain ⟨a,p,rfl⟩ := ExponentialPairing.code_surjective u
  obtain ⟨r,t,rfl⟩ := ExponentialPairing.code_surjective p
  let d := raw a r t
  let w := table N d
  have dne : d ≠ 0 := ne_of_gt (by simp [d,raw])
  have hb : (among branch N).eval w d ≠ 0 := by
    change (step N).eval w d ≠ 0 at hd
    simpa [step,Expression.eval,dne] using hd
  obtain ⟨i,ha,hi⟩ := among_nonzero _ _ _ _ hb
  change tag.eval w (raw a r t) = _ at ha
  rw [tag_raw] at ha
  obtain ⟨m,hm⟩ := i
  change a = ORingStructure.numeral m at ha
  subst a
  refine ⟨⟨m,hm⟩,r,?_⟩
  cases m with
  | zero =>
    have ht : t=0 := by
      by_contra h
      change (branch 0).eval w (raw _ r t) ≠ 0 at hi
      simp [branch,Expression.eval,payload_raw,h] at hi
    subst t
    exact ⟨fun k => k.elim0,rfl⟩
  | succ n =>
    refine ⟨TupleCoding.coordinates .exponential .right n t,?_⟩
    change raw _ r t = raw _ r (pack _ .right n _)
    rw [pack_coordinates]

end CategoricalEssentialIncompleteness.V46.SyntacticDerivation.RecursiveCodes.Traversal
