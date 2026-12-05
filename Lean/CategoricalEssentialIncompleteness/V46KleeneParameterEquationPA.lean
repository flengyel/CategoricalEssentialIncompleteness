/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneAppendEquationPA
public import CategoricalEssentialIncompleteness.V46KleeneGroundSectionPA

/-! # The parameter equation in Kleene's proof of Theorem XXIII

For one parameter and one argument, §65, p. 342, appends
`f(v) = g(numeral e, numeral a, v)` to a fixed system. The given program
number `e` enters the term as a numeral. The following results identify
the new principal letter and the equations of the extended system.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.ParameterEquation
open KleeneEquational.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance parameterEquationISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 := models_of_subtheory (U := 𝗣𝗔) inferInstance

def leftTerm (f : M) : M := appendField (power 2 f) 25

def rightTerm (g e a : M) : M :=
  appendField (appendField (appendField (power 2 g) (numeralValue e)) (numeralValue a)) 25

def row (f g e a : M) : M := equationNumber (leftTerm f) (rightTerm g e a)

def system (d f g e a : M) : M := appendField d (row f g e a)

def applicationFields (f z : M) : Prop :=
  primeProduct z (length z)=z ∧ 0<length z ∧ coordinate 0 z=f ∧
    ∀ i<length z, i≠0 → term (coordinate i z)

theorem headFields {f : M} (hf : letter 29 f) : applicationFields f (power 2 f) := by
  have hl := length_power (letter_pos (by decide : 0<29) hf)
  refine ⟨?_, by rw [hl]; exact _root_.zero_lt_one,coordinate_zero_power _,?_⟩
  · rw [hl]
    simpa only [zero_add,prefix_zero,prime_zero,coordinate_zero_power,one_mul] using
      prefix_succ (power 2 f) (0:M)
  · intro i hi h0
    rw [hl] at hi
    exact (h0 (FFL.FirstOrder.Arithmetic.lt_one_iff_eq_zero.mp hi)).elim

theorem appendFields {f z t : M} (h : applicationFields f z) (ht : term t) :
    applicationFields f (appendField z t) := by
  have hl := length_appendField h.1 (term_pos ht)
  refine ⟨primeProduct_appendField h.1 (term_pos ht),by rw [hl]; exact h.2.1.trans (lt_add_one _),?_,?_⟩
  · rw [coordinate_appendField h.1,ite_eq_right h.2.1.ne]
    exact h.2.2.1
  · intro i hi h0
    rw [hl,FFL.FirstOrder.Arithmetic.lt_succ_iff_le] at hi
    rw [coordinate_appendField h.1]
    rcases hi.lt_or_eq with hlt | heq
    · rw [ite_eq_right hlt.ne]
      exact h.2.2.2 i hlt h0
    · rwa [ite_eq_left heq]

theorem term_of_fields {f z : M} (hf : letter 29 f) (h : applicationFields f z) : term z := by
  apply (term_iff z).mpr
  refine .inr (.inr ⟨h.1,.inr ⟨h.2.1,by rwa [h.2.2.1],?_⟩⟩)
  intro i hi
  by_cases h0 : i=0
  · exact .inl h0
  · exact .inr ⟨coordinate_lt ((prefix_pos _ _).trans_eq h.1) i,h.2.2.2 i hi h0⟩

private theorem variableTerm : term (25 : M) := (term_iff _).mpr (.inr (.inl
  ⟨0, FFL.FirstOrder.Arithmetic.zero_le _, (Rules.symbolValue_zero _ _).symm⟩))

private theorem leftFields {f : M} (hf : letter 29 f) : applicationFields f (leftTerm f) :=
  appendFields (headFields hf) variableTerm

private theorem rightFields {g : M} (hg : letter 29 g) (e a : M) : applicationFields g (rightTerm g e a) :=
  appendFields (appendFields (appendFields (headFields hg) (GroundSection.numeral_term e))
    (GroundSection.numeral_term a)) variableTerm

theorem equationOK_row {f g : M} (hf : letter 29 f) (hg : letter 29 g) (e a : M) :
    equationOK (row f g e a) := by
  simp only [equationOK,row,equation_left,equation_right]
  exact ⟨True.intro,term_of_fields hf (leftFields hf),term_of_fields hg (rightFields hg e a)⟩

theorem systemOK_system {d f g : M} (hd : systemOK d) (hf : letter 29 f) (hg : letter 29 g) (e a : M) :
    systemOK (system d f g e a) := systemOK_appendField hd (equationOK_row hf hg e a)

theorem members {d f g : M} (hd : systemOK d) (hf : letter 29 f) (hg : letter 29 g) (e a c : M) :
    memberAt (system d f g e a) c ↔ memberAt d c ∨ c=row f g e a :=
  memberAt_appendField hd (equationOK_row hf hg e a) c

theorem principal {d f g : M} (hd : systemOK d) (hf : letter 29 f) (hg : letter 29 g) (e a : M) :
    principalFunction (system d f g e a)=f := by
  rw [system,principalFunction,finalEquation_appendField hd.1 (equationOK_pos (equationOK_row hf hg e a)),
    row,equation_left]
  exact (leftFields hf).2.2.1

def rowFormula (N : 𝚺₁.Semisentence 2) (P A E : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 5 :=
  .mkSigma “c f g e a. ∃ n m u v l h s t, !N.val n e ∧ !N.val m a ∧
    !P.val u f 2 ∧ !P.val v g 2 ∧ !A.val l u 25 ∧ !A.val h v n ∧
    !A.val s h m ∧ !A.val t s 25 ∧ !E.val c l t”

def rowGraph := rowFormula numeralGraph powerGraph appendGraph equationGraph

private theorem rowFormula_eval (N : 𝚺₁.Semisentence 2) (P A E : 𝚺₁.Semisentence 3)
    (hn : ∀ n e : M, N.val.Evalb ![n,e] ↔ n=numeralValue e)
    (hp : ∀ u f k : M, P.val.Evalb ![u,f,k] ↔ u=power k f)
    (ha : ∀ l u t : M, A.val.Evalb ![l,u,t] ↔ l=appendField u t)
    (he : ∀ c l r : M, E.val.Evalb ![c,l,r] ↔ c=equationNumber l r) (c f g e a : M) :
    (rowFormula N P A E).val.Evalb ![c,f,g,e,a] ↔ c=row f g e a := by
  simp [rowFormula,hn,hp,ha,he,Matrix.comp_vecCons'',numeral_eq_natCast_app,row,leftTerm,rightTerm]

@[simp] theorem rowGraph_eval (c f g e a : M) : rowGraph.val.Evalb ![c,f,g,e,a] ↔ c=row f g e a :=
  rowFormula_eval numeralGraph powerGraph appendGraph equationGraph
    numeralGraph_eval powerGraph_eval appendGraph_eval equationGraph_eval c f g e a

def systemFormula (R : 𝚺₁.Semisentence 5) (A : 𝚺₁.Semisentence 3) : 𝚺₁.Semisentence 6 :=
  .mkSigma “v d f g e a. ∃ c, !R.val c f g e a ∧ !A.val v d c”

def systemGraph := systemFormula rowGraph appendGraph

private theorem systemFormula_eval (R : 𝚺₁.Semisentence 5) (A : 𝚺₁.Semisentence 3)
    (hr : ∀ c f g e a : M, R.val.Evalb ![c,f,g,e,a] ↔ c=row f g e a)
    (ha : ∀ v d c : M, A.val.Evalb ![v,d,c] ↔ v=appendField d c) (v d f g e a : M) :
    (systemFormula R A).val.Evalb ![v,d,f,g,e,a] ↔ v=system d f g e a := by
  simp [systemFormula,hr,ha,Matrix.comp_vecCons'',system]

@[simp] theorem systemGraph_eval (v d f g e a : M) :
    systemGraph.val.Evalb ![v,d,f,g,e,a] ↔ v=system d f g e a :=
  systemFormula_eval rowGraph appendGraph rowGraph_eval appendGraph_eval v d f g e a

theorem system_primrec (d f g : ℕ) : Primrec₂ (system d f g) := by
  have hn : Primrec (numeralValue (M := ℕ)) :=
    (indexedSymbol_primrec zeroSymbol successorSymbol).of_eq (fun n => (numeralValue_nat n).symm)
  have he : Primrec₂ (equationNumber (M := ℕ)) := equation_primrec.of_eq (fun l r => (equationNumber_nat l r).symm)
  exact (appendField_primrec.comp (Primrec.const d)
    (he.comp (Primrec.const (leftTerm f))
      (appendField_primrec.comp (appendField_primrec.comp
        (appendField_primrec.comp (Primrec.const (power 2 g)) (hn.comp Primrec.fst)) (hn.comp Primrec.snd))
        (Primrec.const 25)))).to₂

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.ParameterEquation
