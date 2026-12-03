/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneFiniteSignatureEvaluationPA
public import CategoricalEssentialIncompleteness.V46KleeneWitnessGuard

/-! # The witness gate as a finite arithmetical interpretation

The standard symbol numbers are chosen by the equational program. The
interpretations of its principal binary function, its four-argument guard,
and the bounded four-argument witness test are fixed by the history graph.
The default is a parameter in the arithmetic formula and can be any element
of the PA model.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition FailureOfComposition.ProofSearch
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionSoundness
namespace GuardInterpretation
open FiniteSignature

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance gateISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

def meaningOfGraph (symbol arity : ℕ) (G : ArithmeticSemiformula M 2)
    (h : ∀ a : M, ∃! o : M, G.Eval ![o,a] id) : Meaning M where
  symbol := symbol
  arity := arity
  graph := G
  apply a := Classical.choose (h a).exists
  defined o a := by
    have ha := Classical.choose_spec (h a).exists
    exact ⟨fun ho => (h a).unique ho ha,fun e => e ▸ ha⟩

def principalFormula (d : M) : ArithmeticSemiformula M 2 :=
  let N : 𝚺₁.Semiformula M 3 := nthDef.rew Rew.emb
  let V : ArithmeticSemiformula M 4 := Rew.emb ▹ WitnessGuard.value
  “o a. ∃ e x, !N.val e a 0 ∧ !N.val x a 1 ∧ !V o &d e x”

def guardFormula (d : M) : ArithmeticSemiformula M 2 :=
  let N : 𝚺₁.Semiformula M 3 := nthDef.rew Rew.emb
  let G : ArithmeticSemiformula M 6 := Rew.emb ▹ WitnessGuard.guardGraph
  “o a. ∃ e x b y, !N.val e a 0 ∧ !N.val x a 1 ∧ !N.val b a 2 ∧ !N.val y a 3 ∧ !G o &d e x b y”

def checkFormula : ArithmeticSemiformula M 2 :=
  let N : 𝚺₁.Semiformula M 3 := nthDef.rew Rew.emb
  let C : 𝚺₀.Semiformula M 5 := WitnessGuard.checkGraph.rew Rew.emb
  “o a. ∃ e x y w, !N.val e a 0 ∧ !N.val x a 1 ∧ !N.val y a 2 ∧ !N.val w a 3 ∧ !C.val o e x y w”

theorem principalFormula_eval (d o a : M) : (principalFormula d).Eval ![o,a] id ↔
    WitnessGuard.value.Evalb ![o,d,nth a 0,nth a 1] := by
  simp [principalFormula,numeral_eq_natCast_app]

theorem guardFormula_eval (d o a : M) : (guardFormula d).Eval ![o,a] id ↔
    WitnessGuard.guardGraph.Evalb ![o,d,nth a 0,nth a 1,nth a 2,nth a 3] := by
  simp [guardFormula,numeral_eq_natCast_app,Matrix.comp_vecCons'']

theorem checkFormula_eval (o a : M) : checkFormula.Eval ![o,a] id ↔
    WitnessGuard.checkGraph.val.Evalb ![o,nth a 0,nth a 1,nth a 2,nth a 3] := by
  simp [checkFormula,numeral_eq_natCast_app,Matrix.comp_vecCons'']

def principal (j : ℕ) (d : M) : Meaning M :=
  meaningOfGraph j 2 (principalFormula d) (fun a => by
    simpa only [principalFormula_eval] using WitnessGuard.value_unique d (nth a 0) (nth a 1))

def guard (j : ℕ) (d : M) : Meaning M :=
  meaningOfGraph j 4 (guardFormula d) (fun a => by
    simpa only [guardFormula_eval] using WitnessGuard.guard_unique d (nth a 0) (nth a 1) (nth a 2) (nth a 3))

def check (j : ℕ) : Meaning M :=
  meaningOfGraph j 4 checkFormula (fun a => by
    simpa only [checkFormula_eval] using WitnessGuard.check_unique (nth a 0) (nth a 1) (nth a 2) (nth a 3))

theorem principal_value (j : ℕ) (d a : M) :
    WitnessGuard.value.Evalb ![(principal j d).apply a,d,nth a 0,nth a 1] :=
  (principalFormula_eval _ _ _).mp (((principal j d).defined _ _).mpr rfl)

theorem guard_value (j : ℕ) (d a : M) :
    WitnessGuard.guardGraph.Evalb ![(guard j d).apply a,d,nth a 0,nth a 1,nth a 2,nth a 3] :=
  (guardFormula_eval _ _ _).mp (((guard j d).defined _ _).mpr rfl)

theorem check_value (j : ℕ) (a : M) :
    WitnessGuard.checkGraph.val.Evalb ![(check (M := M) j).apply a,nth a 0,nth a 1,nth a 2,nth a 3] :=
  (checkFormula_eval _ _).mp (((check (M := M) j).defined _ _).mpr rfl)

private theorem nth_adjoin_three (v t : M) : nth (adjoin v t) 3=nth t 2 := by
  rw [← show (2:M)+1=3 by norm_num,nth_adjoin_succ]

/-- The right-only y and w range independently over the model. Rejected
witnesses use the default completion, and successful witnesses determine
the unique history output. -/
theorem principal_row (p g c : ℕ) (d e x y w : M) :
    (principal p d).apply ?[e,x] =
      (guard g d).apply ?[e,x,(check (M := M) c).apply ?[e,x,y,w],y] := by
  have hv := principal_value p d (?[e,x] : M)
  have hc := check_value c (?[e,x,y,w] : M)
  let b := (check (M := M) c).apply ?[e,x,y,w]
  simp only [nth_adjoin_zero,nth_adjoin_one] at hv
  simp only [nth_adjoin_zero,nth_adjoin_one,nth_adjoin_two,nth_adjoin_three] at hc
  have hgood := WitnessGuard.principal_equation (d := d) (e := e) (x := x) (y := y) (w := w)
    (b := b) (v := (principal p d).apply ?[e,x]) hv hc
  have hread := guard_value g d (?[e,x,b,y] : M)
  simp only [nth_adjoin_zero,nth_adjoin_one,nth_adjoin_two,nth_adjoin_three] at hread
  exact (WitnessGuard.guard_unique d e x b y).unique hgood hread

theorem positive_row (j : ℕ) (d e x v y : M) : (guard j d).apply ?[e,x,v+1,y]=y :=
  (WitnessGuard.guard_unique d e x (v+1) y).unique
    (by simpa only [nth_adjoin_zero,nth_adjoin_one,nth_adjoin_two,nth_adjoin_three] using
      guard_value j d (?[e,x,v+1,y] : M))
    (WitnessGuard.positive_equation d e x v y)

end GuardInterpretation
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.DeductionSoundness
