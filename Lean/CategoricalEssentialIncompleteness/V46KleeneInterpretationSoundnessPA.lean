/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleeneIdentityContextsPA
public import CategoricalEssentialIncompleteness.V46KleeneDerivedEquationShapePA

/-! # Soundness of Kleene's equational deductions for arithmetical term interpretations

Section 56, Df9 substitutes a numeral throughout an equation, and Df10
uses a numerical equation inside a term on the right of another equation.
Assignments below are model-coded lists of variable–value pairs. The
interpretation's value graph is an arithmetic formula with parameters.
Full PA induction applies to internal codes with this graph in the
induction formula.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment

namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
namespace DeductionSoundness
open KleeneEquational.Arithmetic

def lookupBlueprint : VecRec.Blueprint 1 where
  nil := .mkSigma “y x. y=0”
  adjoin := .mkSigma “y p l old x. ∃ a b, !pi₁Def.val a p ∧ !pi₂Def.val b p ∧
    ((x=a ∧ y=b) ∨ (x≠a ∧ y=old))”

section Models
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance soundnessISigmaOne : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 1 :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance
local instance soundnessIOpen : M↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 :=
  models_of_subtheory (U := 𝗜𝚺 1) inferInstance

def lookupConstruction : VecRec.Construction M lookupBlueprint where
  nil _ := 0
  adjoin e p _ old := if e 0=π₁ p then π₂ p else old
  nil_defined := .mk fun v => by simp [lookupBlueprint]
  adjoin_defined := .mk fun v => by
    by_cases h : v 4=π₁ (v 1) <;> simp [lookupBlueprint,h]

def assigned (s x : M) : M := lookupConstruction.result ![x] s

def override (s x b : M) : M := adjoin ⟪x,b⟫ s

theorem assigned_override (s x y b : M) :
    assigned (override s x b) y = if y=x then b else assigned s y := by
  simp [assigned,override,lookupConstruction]

/-- Induction on any arithmetically definable predicate with model parameters. -/
theorem formula_induction (A : ArithmeticSemiformula M 1) {P : M → Prop}
    (hA : ∀ n : M, A.Eval ![n] id ↔ P n) (h0 : P 0)
    (hs : ∀ n, P n → P (n+1)) : ∀ n, P n := by
  classical
  let : M↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Set.univ := by
    apply Semantics.modelsSet_iff.mpr
    intro φ h
    exact Theory.models (T := 𝗣𝗔) M (Or.inr h)
  let : Inhabited M := ⟨0⟩
  apply InductionScheme.succ_induction (P := P) (C := Set.univ) _ h0 hs
  refine ⟨A.enumerateFVar, (Rew.rewriteMap A.idxOfFVar) ▹ A, trivial, ?_⟩
  intro n
  rw [← hA n]
  simp [Semiformula.eval_rewriteMap]

theorem formula_order_induction (A : ArithmeticSemiformula M 1) {P : M → Prop}
    (hA : ∀ n : M, A.Eval ![n] id ↔ P n)
    (hs : ∀ n, (∀ j<n, P j) → P n) : ∀ n, P n := by
  let B : ArithmeticSemiformula M 1 := “n. ∀ j<n, !A j”
  have hb (n : M) : B.Eval ![n] id ↔ ∀ j<n, P j := by simp [B,hA]
  have hall : ∀ n : M, ∀ j<n, P j := by
    apply formula_induction B hb
    · simp
    · intro n ih j hj
      rcases (FFL.FirstOrder.Arithmetic.lt_succ_iff_le.mp hj).lt_or_eq with h | he
      · exact ih j h
      · subst j
        exact hs n ih
  exact fun n => hs n (hall n)

def operandValues (value : M → M → M) (s u j : M) : M :=
  if j≠0 ∧ j<length u then value s (coordinate j u) else 0

/-- The value of a compound depends on its head, its number of fields and
the values of its operands. The first and out-of-range entries supplied to
the operation are zero. The graph can contain arbitrary arithmetic quantifiers. -/
structure TermInterpretation (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  value : M → M → M
  graph : ArithmeticSemiformula M 3
  defined : ∀ o s u : M, graph.Eval ![o,s,u] id ↔ o=value s u
  operation : M → M → (M → M) → M
  zero : ∀ s, value s 21=0
  variable_value : ∀ s x, letter 25 x → value s x=assigned s x
  compound : ∀ s u, 0<length u → primeProduct u (length u)=u → coordinate 0 u≠27 →
    value s u=operation (coordinate 0 u) (length u) (operandValues value s u)

private theorem atom_zero : term (21 : M) := (term_iff _).mpr (.inl rfl)

private theorem function_gt_subscript {p : M} (hp : letter 29 p) : 27<p := by
  rcases IdentitySystem.letter_base_or_gt_subscript hp with h | h
  · rw [h]; norm_num
  · exact h

private theorem substitution_compound_value (I : TermInterpretation M) (s v t u : M)
    (ht : term t) (hu : term u) (hne : u≠v)
    (hat : ¬(u=21 ∨ letter 25 u)) (hl : 0<length u)
    (hc : primeProduct u (length u)=u) (hh : coordinate 0 u≠27)
    (ih : ∀ q<u, term q →
      I.value s (substitutionValue v t q)=I.value (override s v (I.value s t)) q) :
    I.value s (substitutionValue v t u)=I.value (override s v (I.value s t)) u := by
  let d := substitutionValue v t u
  have hpos := term_pos hu
  have hhead := coordinate_ne_zero_of_tuple hc hl
  have hd := substitutionValue_fields v t u ht hpos hl (pos_iff_ne_zero.mpr hhead) hne hat
  change primeProduct d (length d)=d ∧ length d=length u ∧ coordinate 0 d=coordinate 0 u ∧
    ∀ i<length u, i≠0 → coordinate i d=substitutionValue v t (coordinate i u) at hd
  obtain ⟨hdc,hdl,hdh,hargs⟩ := hd
  have hu' : compoundInput u := ⟨.inl hu,hl,hc,hh⟩
  change I.value s d=_
  rw [I.compound s d (hl.trans_eq hdl.symm) hdc (fun he => hh (hdh.symm.trans he)),
    I.compound _ u hl hc hh,hdl,hdh]
  apply congrArg (I.operation (coordinate 0 u) (length u))
  funext i
  by_cases hi : i≠0 ∧ i<length u
  · rw [operandValues, operandValues, hdl, ite_eq_left hi, ite_eq_left hi, hargs i hi.2 hi.1]
    exact ih _ (coordinate_lt hpos _) (compound_operand_term hu' hi.2 hi.1)
  · simp [operandValues,hdl,hi]

/-- Df7 as a substitution lemma for arbitrary model assignments and internal terms. -/
theorem substitution_value (I : TermInterpretation M) (s v t : M)
    (hv : letter 25 v) (ht : term t) (u : M) (hu : term u) :
    I.value s (substitutionValue v t u)=I.value (override s v (I.value s t)) u := by
  let s' := override s v (I.value s t)
  let T : 𝚺₁.Semiformula M 1 := termGraph.sigma.rew Rew.emb
  let S : 𝚺₁.Semiformula M 4 := substitutionValueGraph.rew Rew.emb
  let V := I.graph
  let A : ArithmeticSemiformula M 1 := “u. !T.val u →
    ∃ d o, !S.val d u &v &t ∧ !V o &s d ∧ !V o &s' u”
  have hA (q : M) : A.Eval ![q] id ↔
      (term q → I.value s (substitutionValue v t q)=I.value s' q) := by
    simp [A,T,S,V,I.defined]
  apply formula_order_induction A hA _ u hu
  intro q ih hq
  by_cases he : q=v
  · subst q
    rw [substitutionValue_self,I.variable_value s' v hv, show s'=override s v (I.value s t) from rfl,
      assigned_override, ite_eq_left rfl]
  by_cases hat : q=21 ∨ letter 25 q
  · rw [substitutionValue_atom v t q he hat]
    rcases hat with rfl | hvar
    · rw [I.zero, I.zero]
    · rw [I.variable_value s q hvar,I.variable_value s' q hvar,show s'=override s v (I.value s t) from rfl,
        assigned_override,ite_eq_right he]
  rcases (term_iff q).mp hq with h0 | hvar | ⟨hcanon, ⟨hlen,hhead,_,_⟩ | ⟨hl,hf,_⟩⟩
  · exact (hat (.inl h0)).elim
  · exact (hat (.inr hvar)).elim
  · exact substitution_compound_value I s v t q ht hq he hat
      (by rw [hlen]; norm_num) hcanon (by rw [hhead]; norm_num) ih
  · exact substitution_compound_value I s v t q ht hq he hat hl hcanon
      (function_gt_subscript hf).ne' ih

/-- Equality of the two term values under each coded assignment. -/
def satisfies (I : TermInterpretation M) (d : M) : Prop :=
  ∀ s : M, I.value s (coordinate 1 d)=I.value s (coordinate 2 d)

private theorem substituted_operands {c d t x : M} (hd : equationOK d) (h : substitutes c d t x) :
    coordinate 1 c=substitutionValue x t (coordinate 1 d) ∧
    coordinate 2 c=substitutionValue x t (coordinate 2 d) := by
  have hhead := (congrArg (coordinate 0) hd.1.symm).trans (equation_head _ _)
  have hlen := (congrArg length hd.1.symm).trans
    (equation_length (term_pos hd.2.1) (term_pos hd.2.2))
  have hcanon : primeProduct d (length d)=d := by
    rw [hlen]; exact (primeProduct_three hhead).trans hd.1
  have hcomp : compoundInput d := ⟨.inr hd,by rw [hlen]; norm_num,hcanon,by rw [hhead]; norm_num⟩
  have hout := ((substitutes_compound_iff c d t x h.1 h.2.1 hcomp).mp h).2.2
  exact ⟨hout 1 (by rw [hlen]; norm_num) (by norm_num),
    hout 2 (by rw [hlen]; norm_num) (by norm_num)⟩

/-- Df9 preserves equality at every valuation by changing the value assigned
to the instantiated variable. -/
theorem unary_sound (I : TermInterpretation M) {c d : M} (hr : unaryStep c d)
    (hd : satisfies I d) : satisfies I c := by
  obtain ⟨heq,x,_,t,_,_,_,hs⟩ := hr
  obtain ⟨hl,hr⟩ := substituted_operands heq hs
  intro s
  rw [hl,hr,substitution_value I s x t hs.2.1 hs.1 _ heq.2.1,
    substitution_value I s x t hs.2.1 hs.1 _ heq.2.2]
  exact hd _

/-- Df10 uses equal values in the same term context. Its two premise equations
are evaluated at the current assignment throughout. -/
theorem binary_sound (I : TermInterpretation M) {c d e : M} (hb : binaryStep c d e)
    (hd : satisfies I d) (he : satisfies I e) : satisfies I c := by
  obtain ⟨_,_,hc,u,_,hu,_,hsubL,hsubR⟩ := hb
  have hleft := (congrArg (coordinate 1) hc).trans (equation_left _ _)
  intro s
  have hl := substitution_value I s 25 (coordinate 1 e) hsubL.2.1 hsubL.1 u hu
  have hr := substitution_value I s 25 (coordinate 2 e) hsubR.2.1 hsubR.1 u hu
  rw [←hsubL.2.2.2] at hl
  rw [←hsubR.2.2.2] at hr
  rw [he s] at hl
  exact (congrArg (I.value s) hleft).trans ((hd s).trans (hl.trans hr.symm))

/-- In a model of PA, an interpretation satisfying the equations of a system
satisfies the conclusion of every internal Df12 deduction from that system. -/
theorem deduction_sound (I : TermInterpretation M) (z : M)
    (haxiom : ∀ c : M, memberAt z c → satisfies I c) (w : M) (hw : derives z w) :
    satisfies I (coordinate 0 w) := by
  let C : 𝚺₁.Semiformula M 3 := componentGraph.rew Rew.emb
  let D : 𝚷₁.Semiformula M 2 := deductionTest.pi.rew Rew.emb
  let V := I.graph
  let A : ArithmeticSemiformula M 1 := “w. !D.val w &z →
    ∀ c l r, !C.val c 0 w → !C.val l 1 c → !C.val r 2 c →
      ∀ s, ∃ b, !V b s l ∧ !V b s r”
  have hA (n : M) : A.Eval ![n] id ↔ (derives z n → satisfies I (coordinate 0 n)) := by
    simp [A,C,D,V,I.defined,satisfies]
    constructor
    · intro h hn
      exact h hn _ _ _ rfl rfl rfl
    · rintro h hn _ _ _ rfl rfl rfl
      exact h hn
  apply formula_order_induction A hA _ w hw
  intro n ih h
  rcases (derives_rule z n).mp h with hi | ⟨s,hs,⟨_,hu⟩,hd⟩ |
      ⟨s,hs,t,ht,⟨_,_,hb⟩,hd,he⟩
  · exact haxiom _ hi.1
  · exact unary_sound I hu.2 (ih s hs hd)
  · exact binary_sound I hb.2 (ih s hs hd) (ih t ht he)

end Models
end DeductionSoundness
end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrimeCoordinates
