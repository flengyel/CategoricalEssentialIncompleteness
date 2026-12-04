/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticWordCodes
public import CategoricalEssentialIncompleteness.V46PourElPresentation

/-! # Enumeration of the fixed positive-premise inference relations in Section 8.3

The seven logical axiom schemes have arithmetic graphs. Quantification over
syntax words, capture-free substitution and the absence test are part of
these graphs. The joint rule relation uses the printed words of its premises
and conclusion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

namespace CategoricalEssentialIncompleteness.V46.PourElPresentation.RuleEnumeration
open NamedArithmeticSignature SyntacticPredicates ArithmeticIndexedPAEnumeration ConcreteNamedSubstitution

private abbrev F := ArithmeticIndexedPAEnumeration.formulaCarrier
private abbrev T := SyntacticSyntax.Postfix.carrier false termPolynomial formulaPolynomial

private theorem exists_formula (p : ℕ → Prop) :
    (∃ a : ℕ, F.val.Evalb ![a] ∧ p a) ↔ ∃ φ : Fm, p (formulaCode φ) := by
  constructor
  · rintro ⟨n,hn,h⟩
    obtain ⟨φ,rfl⟩ := (NamedPostfixEncoding.standard_codes_surjective functionSymbols relationSymbols bound).2 n hn
    exact ⟨φ,h⟩
  · rintro ⟨φ,h⟩
    exact ⟨_,NamedPostfixEncoding.formulaCode_member φ,h⟩

private theorem exists_term (p : ℕ → Prop) :
    (∃ a : ℕ, T.val.Evalb ![a] ∧ p a) ↔ ∃ t : Term, p (termCode t) := by
  constructor
  · rintro ⟨n,hn,h⟩
    obtain ⟨t,rfl⟩ := (NamedPostfixEncoding.standard_codes_surjective functionSymbols relationSymbols bound).1 n hn
    exact ⟨t,h⟩
  · rintro ⟨t,h⟩
    exact ⟨_,NamedPostfixEncoding.termCode_member relationSymbols t,h⟩

private def binary (f : Words.Expr → Words.Expr → Words.Expr) : 𝚺₁.Semisentence 3 :=
  let C := Words.graph (f (.slot 0) (.slot 1))
  .mkSigma “out a b. ∃ t v, !pairDef.val t b 0 ∧ !pairDef.val v a t ∧ !C.val out v”

private abbrev I := binary Words.imp
private abbrev Q := binary Words.all
private abbrev E := binary Words.equal
private abbrev N := binary fun a _ => Words.neg a

private theorem binary_eval (f : Words.Expr → Words.Expr → Words.Expr) (z a b : ℕ) :
    (binary f).val.Evalb ![z,a,b] ↔ z = Words.value (f (.slot 0) (.slot 1)) ⟪a,⟪b,0⟫⟫ := by
  simp [binary]

private theorem imp_at (z : ℕ) (φ ψ : Fm) : I.val.Evalb ![z,formulaCode φ,formulaCode ψ] ↔
    z = formulaCode (.imp φ ψ) := by
  rw [binary_eval,Words.imp_value _ _ _ φ ψ (by simp [Words.slotValue]) (by simp [Words.slotValue])]

private theorem all_at (z x : ℕ) (φ : Fm) : Q.val.Evalb ![z,x,formulaCode φ] ↔
    z = formulaCode (.all x φ) := by
  rw [binary_eval,Words.all_value _ _ _ x φ (by simp [Words.slotValue]) (by simp [Words.slotValue])]

private theorem equal_at (z : ℕ) (s t : Term) : E.val.Evalb ![z,termCode s,termCode t] ↔
    z = formulaCode (.equal s t) := by
  rw [binary_eval,Words.equal_value _ _ _ s t (by simp [Words.slotValue]) (by simp [Words.slotValue])]

private theorem neg_at (z : ℕ) (φ : Fm) : N.val.Evalb ![z,formulaCode φ,0] ↔
    z = formulaCode (.neg φ) := by
  rw [binary_eval,Words.neg_value _ _ φ (by simp [Words.slotValue])]

private def substitution : 𝚺₁.Semisentence 4 :=
  let R := substitutionResultGraph variableSymbols functionSymbols relationSymbols bound
  .mkSigma “a x t b. ∃ v, !pairDef.val v a 1 ∧ !R.val v x t b”

private theorem substitution_at (x : ℕ) (t : Term) (φ ψ : Fm) :
    substitution.val.Evalb ![formulaCode ψ,x,termCode t,formulaCode φ] ↔ φ.substitute x t = some ψ := by
  have eq : substitution.val.Evalb ![formulaCode ψ,x,termCode t,formulaCode φ] ↔
      NamedPostfixEncoding.optionCode (some ψ) = NamedPostfixEncoding.optionCode (φ.substitute x t) := by
    simp [substitution]
  exact eq.trans (NamedPostfixEncoding.optionCode_injective.eq_iff.trans eq_comm)

private def absence : 𝚺₁.Semisentence 2 :=
  let V := freeVariablesGraph variableSymbols functionSymbols relationSymbols bound
  .mkSigma “x f. ∃ v, !V.val v f ∧ !memberGraph.val 0 v x”

private theorem absence_at (x : ℕ) (φ : Fm) : absence.val.Evalb ![x,formulaCode φ] ↔ x ∉ φ.freeVariables := by
  simp [absence]

private def one : Carrier := .mkSigma
  “out. ∃ a, !F.val a ∧ ∃ b, !F.val b ∧ ∃ u, !I.val u b a ∧ !I.val out a u”

private def two : Carrier := .mkSigma
  “out. ∃ a, !F.val a ∧ ∃ b, !F.val b ∧ ∃ c, !F.val c ∧
     ∃ u, !I.val u b c ∧ ∃ v, !I.val v a u ∧ ∃ m, !I.val m a b ∧
     ∃ n, !I.val n a c ∧ ∃ h, !I.val h m n ∧ !I.val out v h”

private def three : Carrier := .mkSigma
  “out. ∃ a, !F.val a ∧ ∃ b, !F.val b ∧ ∃ u, !N.val u b 0 ∧ ∃ v, !N.val v a 0 ∧
     ∃ h, !I.val h u v ∧ ∃ t, !I.val t a b ∧ !I.val out h t”

private def instantiation : Carrier := .mkSigma
  “out. ∃ x a, !F.val a ∧ ∃ t, !T.val t ∧ ∃ b, !F.val b ∧
     !substitution.val b x t a ∧ ∃ q, !Q.val q x a ∧ !I.val out q b”

private def distribution : Carrier := .mkSigma
  “out. ∃ x a, !F.val a ∧ ∃ b, !F.val b ∧ !absence.val x a ∧
     ∃ u, !I.val u a b ∧ ∃ v, !Q.val v x u ∧ ∃ t, !Q.val t x b ∧
     ∃ h, !I.val h a t ∧ !I.val out v h”

private def reflexivity : Carrier := .mkSigma “out. ∃ t, !T.val t ∧ !E.val out t t”

private def equalityScheme : Carrier := .mkSigma
  “out. ∃ x a, !F.val a ∧ ∃ u, !T.val u ∧ ∃ t, !T.val t ∧ ∃ b, !F.val b ∧ ∃ c, !F.val c ∧
     !substitution.val b x u a ∧ !substitution.val c x t a ∧ ∃ h, !E.val h u t ∧
     ∃ v, !I.val v b c ∧ !I.val out h v”

@[no_expose] def logicalAxioms : Carrier := .mkSigma “out. !one.val out ∨ !two.val out ∨ !three.val out ∨
  !instantiation.val out ∨ !distribution.val out ∨ !reflexivity.val out ∨ !equalityScheme.val out”

private theorem free_of_result {φ ψ : Fm} {x : ℕ} {t : Term} (h : φ.substitute x t = some ψ) :
    φ.FreeFor x t := (NamedFiniteSyntax.Formula.substitute_isSome_iff φ x t).mp (by simp [h])

theorem logicalAxioms_standard (out : ℕ) : logicalAxioms.val.Evalb ![out] ↔
    ∃ φ : Fm, LogicalAxiom φ ∧ out = formulaCode φ := by
  have schemes : logicalAxioms.val.Evalb ![out] ↔
      one.val.Evalb ![out] ∨ two.val.Evalb ![out] ∨ three.val.Evalb ![out] ∨
      instantiation.val.Evalb ![out] ∨ distribution.val.Evalb ![out] ∨
      reflexivity.val.Evalb ![out] ∨ equalityScheme.val.Evalb ![out] := by
    simp [logicalAxioms]
  rw [schemes]
  simp [-SyntacticSyntax.Postfix.carrier_eval, one, two, three, instantiation, distribution,
    reflexivity, equalityScheme, exists_formula, exists_term, imp_at, neg_at, equal_at, all_at,
    substitution_at, absence_at]
  constructor
  · rintro (⟨a,b,h⟩|⟨a,b,c,h⟩|⟨a,b,h⟩|⟨x,a,t,b,s,h⟩|⟨x,a,na,b,h⟩|⟨t,h⟩|⟨x,a,u,t,b,s,c,r,h⟩)
    · exact ⟨_,.one a b,h⟩
    · exact ⟨_,.two a b c,h⟩
    · exact ⟨_,.three a b,h⟩
    · exact ⟨_,.instantiation x a t b (free_of_result s) s,h⟩
    · exact ⟨_,.distribution x a b na,h⟩
    · exact ⟨_,.reflexivity t,h⟩
    · exact ⟨_,.equality x a u t b c (free_of_result s) (free_of_result r) s r,h⟩
  · rintro ⟨φ,h,rfl⟩
    cases h with
    | one a b => exact Or.inl ⟨a,b,rfl⟩
    | two a b c => exact Or.inr (Or.inl ⟨a,b,c,rfl⟩)
    | three a b => exact Or.inr (Or.inr (Or.inl ⟨a,b,rfl⟩))
    | instantiation x a t b _ s => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x,a,t,b,s,rfl⟩)))
    | distribution x a b na => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x,a,na,b,rfl⟩))))
    | reflexivity t => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t,rfl⟩)))))
    | equality x a u t b c _ _ s r => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x,a,u,t,b,s,c,r,rfl⟩)))))

/-- The numerical relation codes a rule number, its premise slots, and its
conclusion. A unary rule has zero in the unused second slot. -/
def ruleCode (r p q z : ℕ) : ℕ := ⟪r,⟪p,⟪q,z⟫⟫⟫

def arity (r : ℕ) : ℕ := if r = 2 then 2 else 1

theorem arity_positive (r : ℕ) : 0 < arity r := by
  unfold arity
  split <;> decide

@[no_expose] def rules (b : Sentence) : Carrier :=
  let W := SyntaxLabelRecords.fromWordGraph bound
  let B := ArithmeticWordCodes.word b.val
  .mkSigma “k. ∃ r p q z a t, !pairDef.val k r a ∧ !pairDef.val a p t ∧ !pairDef.val t q z ∧
    ((r = 0 ∧ q = 0 ∧ p = !!(B) ∧ ∃ w, !logicalAxioms.val w ∧ !W.val z w) ∨
     (r = 1 ∧ q = 0 ∧ ∃ w, !F.val w ∧ !W.val p w ∧ ∃ x v, !Q.val v x w ∧ !W.val z v) ∨
     (r = 2 ∧ ∃ u, !F.val u ∧ !W.val p u ∧ ∃ v, !F.val v ∧ !W.val z v ∧
       ∃ w, !I.val w u v ∧ !W.val q w))”

/-- The same three relations serve every set of additional axioms. -/
theorem rules_at (b : Sentence) (r p q z : ℕ) : (rules b).val.Evalb ![ruleCode r p q z] ↔
    (r = 0 ∧ q = 0 ∧ p = ArithmeticWordCodes.word b.val ∧
      ∃ φ : Fm, LogicalAxiom φ ∧ z = ArithmeticWordCodes.word φ) ∨
    (r = 1 ∧ q = 0 ∧ ∃ φ : Fm, p = ArithmeticWordCodes.word φ ∧
      ∃ x : ℕ, z = ArithmeticWordCodes.word (.all x φ)) ∨
    (r = 2 ∧ ∃ φ : Fm, p = ArithmeticWordCodes.word φ ∧ ∃ ψ : Fm,
      z = ArithmeticWordCodes.word ψ ∧ q = ArithmeticWordCodes.word (.imp φ ψ)) := by
  have logical (k : ℕ) :
      (∃ w : ℕ, logicalAxioms.val.Evalb ![w] ∧ k = SyntaxLabelRecords.fromPolynomialWord bound w) ↔
      ∃ φ : Fm, LogicalAxiom φ ∧ k = ArithmeticWordCodes.word φ := by
    constructor
    · rintro ⟨w,hw,h⟩
      obtain ⟨φ,hφ,rfl⟩ := (logicalAxioms_standard w).mp hw
      exact ⟨φ,hφ,h⟩
    · rintro ⟨φ,hφ,h⟩
      exact ⟨_,(logicalAxioms_standard _).mpr ⟨φ,hφ,rfl⟩,h⟩
  simp [-SyntacticSyntax.Postfix.carrier_eval,rules,ruleCode,logical,exists_formula,imp_at,all_at,
    ArithmeticWordCodes.word,numeral_eq_natCast_app]

theorem uniformly_enumerable (b : Sentence) : REPred (fun k : ℕ => (rules b).val.Evalb ![k]) :=
  ArithmeticSentenceInseparability.carrier_enumerable (rules b)

open ArithmeticWordCodes (word)

/-- Closure of a set of words under the three enumerated rules.
The second premise is used exactly at the modus ponens rule. -/
def ClosedUnderRules (b : Sentence) (U : Set ℕ) : Prop :=
  ∀ r p q z : ℕ, (rules b).val.Evalb ![ruleCode r p q z] →
    p ∈ U → (r = 2 → q ∈ U) → z ∈ U

private def derivableWords (A : Set Sentence) (b : Sentence) : Set ℕ :=
  {z | ∃ φ : Fm, Derives A [b.val] φ ∧ z = word φ}

private theorem derives_of_mem {A : Set Sentence} {b : Sentence} {φ : Fm}
    (mem : word φ ∈ derivableWords A b) : Derives A [b.val] φ := by
  obtain ⟨ψ, h, equal⟩ := mem
  obtain rfl := ArithmeticWordCodes.word_injective equal
  exact h

private theorem derivableWords_closed (A : Set Sentence) (b : Sentence) :
    ClosedUnderRules b (derivableWords A b) := by
  intro r p q z rule hp hq
  rcases (rules_at b r p q z).mp rule with logical | gen | mp
  · obtain ⟨rfl, rfl, rfl, φ, scheme, rfl⟩ := logical
    refine ⟨φ, .logical scheme ?_, rfl⟩
    intro ψ hψ
    obtain rfl := List.mem_singleton.mp hψ
    exact derives_of_mem hp
  · obtain ⟨rfl, rfl, φ, rfl, x, rfl⟩ := gen
    exact ⟨.all x φ, .generalization x (derives_of_mem hp), rfl⟩
  · obtain ⟨rfl, φ, rfl, ψ, rfl, rfl⟩ := mp
    exact ⟨ψ, .modusPonens (derives_of_mem hp) (derives_of_mem (hq rfl)), rfl⟩

/-- For arbitrary sentence axioms, the derivable formula words form the least
set containing the axiom words and closed under the enumerated rules. -/
theorem derives_iff_mem_closed (A : Set Sentence) (b : Sentence) (φ : Fm) :
    Derives A [b.val] φ ↔
      ∀ U : Set ℕ, (∀ s ∈ A, word s.val ∈ U) → ClosedUnderRules b U → word φ ∈ U := by
  constructor
  · intro h U axioms closed
    induction h with
    | «axiom» s hs => exact axioms s hs
    | @logical ψ scheme _ ih =>
      apply closed 0 (word b.val) 0 (word ψ)
      · exact (rules_at b 0 _ 0 _).mpr (Or.inl ⟨rfl, rfl, rfl, ψ, scheme, rfl⟩)
      · exact ih b.val (by simp)
      · simp
    | @generalization x ψ _ ih =>
      apply closed 1 (word ψ) 0 (word (.all x ψ))
      · exact (rules_at b 1 _ 0 _).mpr (Or.inr (Or.inl ⟨rfl, rfl, ψ, rfl, x, rfl⟩))
      · exact ih
      · simp
    | @modusPonens ψ χ _ _ left right =>
      apply closed 2 (word ψ) (word (.imp ψ χ)) (word χ)
      · exact (rules_at b 2 _ _ _).mpr (Or.inr (Or.inr ⟨rfl, ψ, rfl, χ, rfl, rfl⟩))
      · exact left
      · exact fun _ => right
  · intro h
    exact derives_of_mem (h (derivableWords A b)
      (fun s hs => ⟨s.val, .axiom s hs, rfl⟩) (derivableWords_closed A b))

def sentenceAxioms : Carrier :=
  let A := ArithmeticIndexedPAEnumeration.axiomCodes
  let W := SyntaxLabelRecords.fromWordGraph bound
  .mkSigma “z. ∃ w, !A.val w ∧ !W.val z w”

private theorem written_axioms (A : Carrier)
    (sentences : ∀ w : ℕ, A.val.Evalb ![w] → ∃ φ : Fm, φ.freeVariables = [] ∧ w = formulaCode φ)
    (z : ℕ) : (∃ w : ℕ, A.val.Evalb ![w] ∧ z = SyntaxLabelRecords.fromPolynomialWord bound w) ↔
      ∃ s ∈ axioms A, z = ArithmeticWordCodes.word s.val := by
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨φ,closed,rfl⟩ := sentences w hw
    exact ⟨⟨φ,closed⟩,hw,h⟩
  · rintro ⟨s,hs,h⟩
    exact ⟨_,hs,h⟩

theorem sentenceAxioms_at (z : ℕ) : sentenceAxioms.val.Evalb ![z] ↔
    ∃ s ∈ axioms ArithmeticIndexedPAEnumeration.axiomCodes, z = ArithmeticWordCodes.word s.val := by
  have hx : sentenceAxioms.val.Evalb ![z] ↔ ∃ w : ℕ, ArithmeticIndexedPAEnumeration.axiomCodes.val.Evalb ![w] ∧
      z = SyntaxLabelRecords.fromPolynomialWord bound w := by simp [sentenceAxioms]
  refine hx.trans (written_axioms _ (fun w hw => ?_) z)
  obtain ⟨φ, ax, eq⟩ := (ArithmeticIndexedPAEnumeration.axiomCodes_standard w).mp hw
  exact ⟨φ, ax.1, eq.symm⟩

theorem axioms_enumerable : REPred (fun z : ℕ => sentenceAxioms.val.Evalb ![z]) :=
  ArithmeticSentenceInseparability.carrier_enumerable sentenceAxioms

end CategoricalEssentialIncompleteness.V46.PourElPresentation.RuleEnumeration
