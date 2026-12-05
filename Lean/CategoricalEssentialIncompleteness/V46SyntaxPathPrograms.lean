/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxPathEndpoints

/-! # Primitive recursion for reading and recording syntax stack paths -/
@[expose] public section
noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding SyntacticSyntax.Postfix
open SyntacticSyntax.NatVectors

private theorem sorts_primrec : Primrec (sorts : ℕ → ℕ) := by
  have step : Primrec₂ (fun (_ : ℕ) (t : ℕ × List ℕ × ℕ) =>
      (sortsConstruction (M := ℕ)).adjoin ![] t.1 (pack t.2.1) t.2.2) :=
    Primrec.to₂ <| adjoin_primrec.comp (pi2_primrec.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h := vecRec_primrec (sortsConstruction (M := ℕ)) (fun _ : ℕ => ![]) (Primrec.const 0) step
  exact h.comp (Primrec.pair (Primrec.const 0) Primrec.id)

private theorem statusSort_primrec : Primrec (statusSort : ℕ → ℕ) := by
  classical
  have h : Primrec (fun s : ℕ => if s = 0 then 0 else Nat.succ (sorts (Arithmetic.sub s 1))) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 0)
      (Primrec.succ.comp (sorts_primrec.comp (arithmetic_sub_primrec.comp Primrec.id (Primrec.const 1))))
  apply Primrec.of_eq h
  intro s
  by_cases hs : s = 0
  · simp [statusSort, hs]
  · simp [statusSort, hs]
    rfl

theorem lowerAt_primrec (a b : RawPolynomial) : Primrec₂ (lowerAt a b : ℕ → ℕ → ℕ) := by
  have args : Primrec (fun p : ℕ × ℕ => ((p.1, (1 : ℕ)), p.2+1)) :=
    Primrec.pair (Primrec.pair Primrec.fst (Primrec.const 1)) (Primrec.succ.comp Primrec.snd)
  have state := (runPrefix_primrec a b).comp args
  exact Primrec.to₂ <| sndIdx_primrec.comp
    (arithmetic_sub_primrec.comp (statusSort_primrec.comp state) (Primrec.const 1))

theorem recordPrefix_primrec (a b : RawPolynomial) :
    Primrec (fun p : (ℕ × ℕ) × ℕ => recordPrefix a b p.1.1 p.1.2 p.2) := by
  have step : Primrec₂ (fun (p : ℕ × ℕ) (t : ℕ × ℕ) =>
      (recording (M := ℕ) a b).succ ![p.1, p.2] t.1 t.2) :=
    Primrec.to₂ <| concat_primrec.comp (Primrec.snd.comp Primrec.snd)
      (pair_primrec.comp
        (nth_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        ((lowerAt_primrec a b).comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
  exact pr_primrec (recording (M := ℕ) a b) (fun p : ℕ × ℕ => ![p.1, p.2]) (Primrec.const 0) step

theorem decorate_primrec (a b : RawPolynomial) : Primrec (decorate a b (M := ℕ)) := by
  have args : Primrec (fun w : ℕ => ((w, w), len w)) :=
    Primrec.pair (Primrec.pair Primrec.id Primrec.id) len_primrec
  exact Primrec.of_eq ((recordPrefix_primrec a b).comp args) (fun _ => rfl)

theorem labels_primrec : Primrec (labels (M := ℕ)) :=
  RecordExpression.map_primrec (.first .input)

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
