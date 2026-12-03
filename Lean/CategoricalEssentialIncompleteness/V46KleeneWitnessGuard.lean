/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46BoundedHistoryCertificates
public import CategoricalEssentialIncompleteness.V46CertificateNumbering

/-! # A total interpretation of an equational test for a computation witness

The principal equation has the output and its witness as right-side variables.
A positive test returns that output. A rejected test returns the value of the
principal function at the supplied program and input. Any default can be used
where the history graph is undefined.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.WitnessGuard

def valueFormula (H : 𝚺₁.Semisentence 3) : ArithmeticSemisentence 4 :=
  “v d e x. !H.val e x v ∨ ((¬∃ y, !H.val e x y) ∧ v=d)”

def guardFormula (V : ArithmeticSemisentence 4) : ArithmeticSemisentence 6 :=
  “v d e x b y. (b=0 ∧ !V v d e x) ∨ (b≠0 ∧ v=y)”

def checkFormula (B : 𝚺₀.Semisentence 4) : 𝚺₀.Semisentence 5 := .mkSigma
  “b e x y w. (!B.val w e x y ∧ b=1) ∨ (¬!B.val w e x y ∧ b=0)”

abbrev value := valueFormula UniformTrace.graph
abbrev guardGraph := guardFormula value
abbrev checkGraph := checkFormula BoundedHistoryCertificates.matrix

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem valueFormula_eval (H : 𝚺₁.Semisentence 3) (v d e x : M) :
    (valueFormula H).Evalb ![v,d,e,x] ↔ H.val.Evalb ![e,x,v] ∨
      (¬∃ z : M, H.val.Evalb ![e,x,z]) ∧ v=d := by
  simp [valueFormula]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem guardFormula_eval (V : ArithmeticSemisentence 4) (v d e x b y : M) :
    (guardFormula V).Evalb ![v,d,e,x,b,y] ↔ (b=0 ∧ V.Evalb ![v,d,e,x]) ∨ (b≠0 ∧ v=y) := by
  simp [guardFormula,Matrix.comp_vecCons'']

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem checkFormula_eval (B : 𝚺₀.Semisentence 4) (b e x y w : M) :
    (checkFormula B).val.Evalb ![b,e,x,y,w] ↔
      (B.val.Evalb ![w,e,x,y] ∧ b=1) ∨ (¬B.val.Evalb ![w,e,x,y] ∧ b=0) := by
  simp [checkFormula,Matrix.comp_vecCons'']

theorem value_unique (d e x : M) : ∃! v : M, value.Evalb ![v,d,e,x] := by
  classical
  by_cases h : ∃ y : M, UniformTrace.graph.val.Evalb ![e,x,y]
  · obtain ⟨y,hy⟩ := h
    refine ⟨y,(valueFormula_eval _ _ _ _ _).mpr (.inl hy),?_⟩
    intro v hv
    obtain hv | ⟨hn,_⟩ := (valueFormula_eval _ _ _ _ _).mp hv
    · exact UniformTrace.output_unique e x v y hv hy
    · exact (hn ⟨y,hy⟩).elim
  · refine ⟨d,(valueFormula_eval _ _ _ _ _).mpr (.inr ⟨h,rfl⟩),?_⟩
    intro v hv
    exact ((valueFormula_eval _ _ _ _ _).mp hv).elim (fun hy => (h ⟨v,hy⟩).elim) And.right

theorem guard_unique (d e x b y : M) : ∃! v : M, guardGraph.Evalb ![v,d,e,x,b,y] := by
  by_cases hb : b=0
  · simpa [guardFormula_eval,hb] using value_unique d e x
  · simp [guardFormula_eval,hb]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem check_unique (e x y w : M) : ∃! b : M, checkGraph.val.Evalb ![b,e,x,y,w] := by
  by_cases h : BoundedHistoryCertificates.matrix.val.Evalb ![w,e,x,y] <;> simp [checkFormula_eval,h]

theorem principal_equation {d e x y w b v : M}
    (hv : value.Evalb ![v,d,e,x]) (hc : checkGraph.val.Evalb ![b,e,x,y,w]) :
    guardGraph.Evalb ![v,d,e,x,b,y] := by
  apply (guardFormula_eval _ _ _ _ _ _ _).mpr
  rcases (checkFormula_eval _ _ _ _ _ _).mp hc with ⟨hw,rfl⟩ | ⟨_,rfl⟩
  · have hy := (BoundedHistoryCertificates.matrix_eval e x y).mpr ⟨w,hw⟩
    have hyv := (valueFormula_eval _ y d e x).mpr (.inl hy)
    exact .inr ⟨ne_of_gt _root_.zero_lt_one,(value_unique d e x).unique hv hyv⟩
  · exact .inl ⟨rfl,hv⟩

theorem positive_equation (d e x t y : M) : guardGraph.Evalb ![y,d,e,x,t+1,y] :=
  (guardFormula_eval _ _ _ _ _ _ _).mpr (.inr ⟨(lt_of_le_of_lt zero_le (lt_add_one t)).ne', rfl⟩)

theorem every_default (e x y : M) : UniformTrace.graph.val.Evalb ![e,x,y] ↔
    ∀ d : M, value.Evalb ![y,d,e,x] := by
  constructor
  · exact fun h d => (valueFormula_eval _ _ _ _ _).mpr (.inl h)
  · intro h
    exact ((valueFormula_eval _ _ _ _ _).mp (h (y+1))).elim id
      (fun hn => ((lt_add_one y).ne hn.2).elim)

end Models

def equations (H : 𝚺₁.Semisentence 3) (V : ArithmeticSemisentence 4) (P : ArithmeticSemisentence 6)
    (C : 𝚺₀.Semisentence 5) : ArithmeticSentence :=
  “(∀ d e x, ∃! v, !V v d e x) ∧ (∀ d e x b y, ∃! v, !P v d e x b y) ∧
    (∀ e x y w, ∃! b, !C.val b e x y w) ∧
    (∀ d e x y w b v, !V v d e x → !C.val b e x y w → !P v d e x b y) ∧
    (∀ d e x t y, !P y d e x (t+1) y) ∧ ∀ e x y, !H.val e x y ↔ ∀ d, !V y d e x”

private theorem equations_eval (H : 𝚺₁.Semisentence 3) (V : ArithmeticSemisentence 4) (P : ArithmeticSemisentence 6)
    (C : 𝚺₀.Semisentence 5) {M : Type} [ORingStructure M] : M↓[ℒₒᵣ] ⊧ equations H V P C ↔
      (∀ d e x : M, ∃! v : M, V.Evalb ![v,d,e,x]) ∧
      (∀ d e x b y : M, ∃! v : M, P.Evalb ![v,d,e,x,b,y]) ∧
      (∀ e x y w : M, ∃! b : M, C.val.Evalb ![b,e,x,y,w]) ∧
      (∀ d e x y w b v : M, V.Evalb ![v,d,e,x] → C.val.Evalb ![b,e,x,y,w] → P.Evalb ![v,d,e,x,b,y]) ∧
      (∀ d e x t y : M, P.Evalb ![y,d,e,x,t+1,y]) ∧
      ∀ e x y : M, H.val.Evalb ![e,x,y] ↔ ∀ d : M, V.Evalb ![y,d,e,x] := by
  simp [models_iff,equations,Matrix.comp_vecCons'']

theorem equations_PA : 𝗣𝗔 ⊢ equations UniformTrace.graph value guardGraph checkGraph := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  exact (equations_eval _ _ _ _).mpr ⟨value_unique,guard_unique,check_unique,
    fun _ _ _ _ _ _ _ => principal_equation,positive_equation,every_default⟩

def checkValue (e x y w : ℕ) : ℕ := by
  classical
  exact if BoundedHistoryCertificates.matrix.val.Evalb ![w,e,x,y] then 1 else 0

theorem checkValue_primrec :
    Primrec (fun p : ℕ × ℕ × ℕ × ℕ => checkValue p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  classical
  let B := BoundedHistoryCertificates.matrix
  have ht := (delta0_primrec Empty.elim B.sigma_prop).comp
    (Primrec.vector_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.vector_cons.comp Primrec.fst
        (Primrec.vector_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.vector_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.const List.Vector.nil)))))
  have hB : PrimrecPred (fun p : ℕ × ℕ × ℕ × ℕ => B.val.Evalb ![p.2.2.2,p.1,p.2.1,p.2.2.1]) :=
    ht.of_eq fun _ => by simp [List.Vector.cons_get,Semiformula.Evalb]
  exact Primrec.ite hB (Primrec.const 1) (Primrec.const 0)

end CategoricalEssentialIncompleteness.V46.KleeneEquational.WitnessGuard
