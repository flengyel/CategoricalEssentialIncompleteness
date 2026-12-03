/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneBoundedSubstitutionFields

/-! # The four local cases of Kleene's substitution test

Df7 first tests the variable being replaced, then other atoms, then
the head and operands of a compound. At a discrepancy in the last case,
one prime identifies the offending operand in both expressions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSubstitution

def inputTest (V T E : 𝚺₀.Semisentence 1) : 𝚺₀.Semisentence 3 := .mkSigma
  “a x t. !T.val t ∧ !V.val x ∧ (!T.val a ∨ !E.val a)”

def atomTest (V : 𝚺₀.Semisentence 1) : 𝚺₀.Semisentence 1 := .mkSigma “a. a=21 ∨ !V.val a”

def mismatchTest (V T E : 𝚺₀.Semisentence 1) (P : 𝚺₀.Semisentence 3) : 𝚺₀.Semisentence 4 :=
  let I := inputTest V T E
  let A := atomTest V
  let H := headerTest P
  .mkSigma “a b x t. ¬!I.val a x t ∨ (a=x ∧ b≠t) ∨
    (a≠x ∧ !A.val a ∧ b≠a) ∨ (a≠x ∧ ¬!A.val a ∧ ¬!H.val a b)”

def operandTest (V T E : 𝚺₀.Semisentence 1) (P : 𝚺₀.Semisentence 3) : 𝚺₀.Semisentence 6 :=
  let I := inputTest V T E
  let A := atomTest V
  let H := headerTest P
  let F := fieldTest P
  .mkSigma “a b x t u v. !I.val a x t ∧ a≠x ∧ ¬!A.val a ∧ !H.val a b ∧ !F.val a b u v”

def substitution (V T E : 𝚺₀.Semisentence 1) (P : 𝚺₀.Semisentence 3) : 𝚺₀.Semisentence 4 :=
  test (mismatchTest V T E P) (operandTest V T E P)

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance substitutionLocalSigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

def input (a x t : M) : Prop := term t ∧ letter 25 x ∧ (term a ∨ equationOK a)
def atom (a : M) : Prop := a=21 ∨ letter 25 a

def mismatch (a b x t : M) : Prop := ¬input a x t ∨ (a=x ∧ b≠t) ∨
  (a≠x ∧ atom a ∧ b≠a) ∨ (a≠x ∧ ¬atom a ∧ ¬header a b)

def operand (a b x t u v : M) : Prop :=
  input a x t ∧ a≠x ∧ ¬atom a ∧ header a b ∧ field a b u v

theorem operand_bounds {a b x t u v : M} (h : operand a b x t u v) :
    0<u ∧ 0<v ∧ u≤log a ∧ v≤log b := by
  obtain ⟨_,_,_,hh,i,_,hi,rfl,rfl⟩ := h
  exact ⟨pos_iff_ne_zero.mpr hi,pos_iff_ne_zero.mpr ((hh.2.2.1 i).mp hi),
    BoundedDeductionTable.coordinate_le_log hh.1 i,BoundedDeductionTable.coordinate_le_log hh.2.1 i⟩

private theorem no_mismatch {a b x t : M} (h : substitutes b a t x) : ¬mismatch a b x t := by
  have hi : input a x t := ⟨h.1,h.2.1,h.2.2.1⟩
  rintro (hn | ⟨rfl,hn⟩ | ⟨hne,hat,hn⟩ | ⟨hne,hat,hn⟩)
  · exact hn hi
  · exact hn (h.2.2.2.trans (substitutionValue_self _ _))
  · exact hn (h.2.2.2.trans (substitutionValue_atom x t a hne hat))
  · exact hn (header_of_substitution (NumeralInstantiation.expression_compound hi.2.2 hat) hne hat h)

private theorem operand_agrees {a b x t u v : M} (h : substitutes b a t x) (edge : operand a b x t u v) :
    substitutes v u t x := by
  obtain ⟨hi,_,hat,_,i,hiz,hd,rfl,rfl⟩ := edge
  have hc := NumeralInstantiation.expression_compound hi.2.2 hat
  have ilt := (support_of_tuple hc.2.2.1 i).mp hd
  have hfields := (substitutes_compound_iff b a t x hi.1 hi.2.1 hc).mp h
  exact ⟨hi.1,hi.2.1,.inl (compound_operand_term hc ilt hiz),hfields.2.2 i ilt hiz⟩

/-- A failing Df7 comparison ends at the present expression or has a failing
Df7 comparison at two proper operands occupying the same prime. -/
theorem discrepancy (a b x t : M) : ¬substitutes b a t x ↔ mismatch a b x t ∨
    ∃ u<a, ∃ v<b, operand a b x t u v ∧ ¬substitutes v u t x := by
  constructor
  · intro fail
    by_cases hi : input a x t
    · by_cases he : a=x
      · refine .inl (.inr (.inl ⟨he,?_⟩))
        intro hb
        exact fail ⟨hi.1,hi.2.1,hi.2.2,by rw [he,substitutionValue_self,hb]⟩
      · by_cases hat : atom a
        · refine .inl (.inr (.inr (.inl ⟨he,hat,?_⟩)))
          intro hb
          exact fail ⟨hi.1,hi.2.1,hi.2.2,hb.trans (substitutionValue_atom x t a he hat).symm⟩
        · by_cases hh : header a b
          · have hc := NumeralInstantiation.expression_compound hi.2.2 hat
            have someBad : ∃ i<length a, i≠0 ∧ coordinate i b≠substitutionValue x t (coordinate i a) := by
              by_contra hn
              apply fail
              apply (substitutes_compound_iff b a t x hi.1 hi.2.1 hc).mpr
              exact ⟨length_of_header hc hh,hh.2.2.2.symm,fun i hil hiz =>
                Classical.byContradiction (fun h => hn ⟨i,hil,hiz,h⟩)⟩
            obtain ⟨i,hil,hiz,hd⟩ := someBad
            have ha := (support_of_tuple hc.2.2.1 i).mpr hil
            exact .inr ⟨coordinate i a,coordinate_lt hh.1 i,coordinate i b,coordinate_lt hh.2.1 i,
              ⟨hi,he,hat,hh,i,hiz,ha,rfl,rfl⟩,fun hs => hd hs.2.2.2⟩
          · exact .inl (.inr (.inr (.inr ⟨he,hat,hh⟩)))
    · exact .inl (.inl hi)
  · rintro (localFail | ⟨_,_,_,_,edge,fail⟩) hs
    · exact no_mismatch hs localFail
    · exact fail (operand_agrees hs edge)

variable {V T E : 𝚺₀.Semisentence 1} {P : 𝚺₀.Semisentence 3}

private theorem input_eval
    (hV : ∀ i : M, V.val.Evalb ![i] ↔ letter 25 i)
    (hT : ∀ i : M, T.val.Evalb ![i] ↔ term i)
    (hE : ∀ i : M, E.val.Evalb ![i] ↔ equationOK i) (a x t : M) :
    (inputTest V T E).val.Evalb ![a,x,t] ↔ input a x t := by
  simp [inputTest,input,hV,hT,hE]

private theorem atom_eval (hV : ∀ i : M, V.val.Evalb ![i] ↔ letter 25 i) (a : M) :
    (atomTest V).val.Evalb ![a] ↔ atom a := by
  simp [atomTest,atom,hV,numeral_eq_natCast_app]

theorem mismatch_eval
    (hV : ∀ i : M, V.val.Evalb ![i] ↔ letter 25 i)
    (hT : ∀ i : M, T.val.Evalb ![i] ↔ term i)
    (hE : ∀ i : M, E.val.Evalb ![i] ↔ equationOK i) (hP : valuationLaw P M) (a b x t : M) :
    (mismatchTest V T E P).val.Evalb ![a,b,x,t] ↔ mismatch a b x t := by
  simp [mismatchTest,mismatch,input_eval hV hT hE,atom_eval hV,header_eval P hP]

theorem operand_eval
    (hV : ∀ i : M, V.val.Evalb ![i] ↔ letter 25 i)
    (hT : ∀ i : M, T.val.Evalb ![i] ↔ term i)
    (hE : ∀ i : M, E.val.Evalb ![i] ↔ equationOK i) (hP : valuationLaw P M) (a b x t u v : M) :
    (operandTest V T E P).val.Evalb ![a,b,x,t,u,v] ↔ operand a b x t u v := by
  by_cases ha : 0<a
  · simp [operandTest,operand,input_eval hV hT hE,atom_eval hV,header_eval P hP,field_eval P hP ha]
  · have hh : ¬header a b := fun h => ha h.1
    simp [operandTest,operand,input_eval hV hT hE,atom_eval hV,header_eval P hP,hh]

/-- All four inputs range over the PA model. Only the bounded recognizers for
letters, terms, equations and single prime valuations are parameters. -/
theorem substitution_eval
    (hV : ∀ i : M, V.val.Evalb ![i] ↔ letter 25 i)
    (hT : ∀ i : M, T.val.Evalb ![i] ↔ term i)
    (hE : ∀ i : M, E.val.Evalb ![i] ↔ equationOK i) (hP : valuationLaw P M) (d e t x : M) :
    (substitution V T E P).val.Evalb ![d,e,t,x] ↔ substitutes d e t x := by
  apply test_eval_of_rule
  · intro a b
    simpa only [mismatch_eval hV hT hE hP,operand_eval hV hT hE hP] using discrepancy a b x t
  · intro a b u v edge
    exact operand_bounds ((operand_eval hV hT hE hP a b x t u v).mp edge)

end Models
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates.BoundedSubstitution
