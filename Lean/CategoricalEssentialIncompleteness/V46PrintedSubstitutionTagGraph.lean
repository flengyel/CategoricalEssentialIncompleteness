/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46PrintedSubstitutionTag
public import CategoricalEssentialIncompleteness.V46NumericalArithmeticAlgorithms

/-! # The arithmetic graph of the numerical substitution tag -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped Classical

namespace CategoricalEssentialIncompleteness.V46.PrintedSubstitutionTag

open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding
open SyntaxLabelRecords SyntaxLabelRecords.Constructor ConcreteNamedSubstitution

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def recordExpression {d : ℕ} : List (Constructor d) → RecordExpression
  | [] => .number 0
  | c :: cs => .ifEqual .input (c.printed (.label .input)) (.number 1) (recordExpression cs)

@[simp] theorem recordExpression_eval {d : ℕ} (cs : List (Constructor d)) (r : M) :
    (recordExpression cs).eval r = if recordTest cs r then 1 else 0 := by
  induction cs with
  | nil => simp [recordExpression,RecordExpression.eval,recordTest]
  | cons c cs ih =>
    simp only [recordExpression,RecordExpression.eval,printed_eval,ih,recordTest,Nat.cast_one]
    by_cases h : r = c.record (ExponentialLists.entry r 1)
    · rw [ite_eq_left h,ite_eq_left (Or.inl h)]
    · rw [ite_eq_right h]
      by_cases ht : recordTest cs r
      · rw [ite_eq_left ht,ite_eq_left (Or.inr ht)]
      · rw [ite_eq_right ht,ite_eq_right (not_or.mpr ⟨h,ht⟩)]

variable (V : Carrier) (σ π : ℕ → Carrier) (d : ℕ)

/-- The arithmetical check of the record lengths, constructor tags, stack sorts and final stack. -/
def parseGraph (s : Bool) : 𝚺₁.Semisentence 2 :=
  let Z := ExponentialLists.lengthGraph
  let I := ExponentialLists.entryGraph
  let C := (recordExpression (all d)).graph
  let W := toWordGraph d
  let R := Postfix.runGraph (termShape V σ d) (formulaShape V π d)
  let K := (RecordExpression.number (if s then 1 else 0)).graph
  .mkSigma “b z. ∃ l w u k p q, !Z.val l z ∧ !W.val w z ∧ !R.val u w 1 ∧
    !K.val k z ∧ !pairDef.val p w k ∧ !adjoinDef.val q p 0 ∧
    ((b = 1 ∧ u = q + 1 ∧ ∀ i < l, ∃ t, !I.val t z i ∧ !C.val 1 t) ∨
     (b = 0 ∧ (u ≠ q + 1 ∨ ∃ i < l, ∃ t, !I.val t z i ∧ !C.val 0 t)))”

@[simp] theorem parseGraph_eval (s : Bool) (b z : M) :
    (parseGraph V σ π d s).val.Evalb ![b,z] ↔ b = if Parses V σ π d s z then 1 else 0 := by
  cases s <;> simp [parseGraph,Parses,RecordExpression.eval] <;> split_ifs <;> simp_all <;> grind

/-- The all-code graph gives the raw flag on well-sorted inputs and zero on every failed parse. -/
def tagGraph : 𝚺₁.Semisentence 4 :=
  let T := parseGraph V σ π d false
  let F := parseGraph V σ π d true
  let W := toWordGraph d
  let G := substitutionFreeForGraph V σ π d
  .mkSigma “b x t z. ∃ c e u v r, !T.val c t ∧ !F.val e z ∧ !W.val u t ∧
    !W.val v z ∧ !G.val r x u v ∧ ((c = 1 ∧ e = 1 ∧ b = r) ∨ ((c = 0 ∨ e = 0) ∧ b = 0))”

@[simp] theorem tagGraph_eval (b x t z : M) :
    (tagGraph V σ π d).val.Evalb ![b,x,t,z] ↔ b = tag V σ π d x t z := by
  by_cases hp : Parses V σ π d false t <;> by_cases hq : Parses V σ π d true z <;>
    simp [tagGraph,tag,hp,hq]

def tagTotalSentence : ArithmeticSentence :=
  let G := tagGraph V σ π d
  “∀ x t z, ∃! b, !G.val b x t z”

theorem tag_total_PA : 𝗣𝗔 ⊢ tagTotalSentence V σ π d := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff]
  simp [tagTotalSentence]

/-- Changing all three symbol predicates gives the identical arithmetical parsing formula. -/
theorem parseGraph_signature (W : Carrier) (τ ρ : ℕ → Carrier) (s : Bool) :
    parseGraph V σ π d s = parseGraph W τ ρ d s := by
  have a := (NumericalDerivationInterpretation.Parser.runGraph_map (fun _ => zeroCarrier)
    (termShape V σ d) (formulaShape V π d)).symm
  have b := NumericalDerivationInterpretation.Parser.runGraph_map (fun _ => zeroCarrier)
    (termShape W τ d) (formulaShape W ρ d)
  simp only [termShape,formulaShape,SyntaxOperationsTransport.mapCoefficients_termExpression,
    SyntaxOperationsTransport.mapCoefficients_formulaExpression] at a b
  have h := a.trans b
  simp only [parseGraph,termShape,formulaShape,h]

theorem parses_signature (W : Carrier) (τ ρ : ℕ → Carrier) (s : Bool) (z : M) :
    Parses V σ π d s z ↔ Parses W τ ρ d s z := by
  have one (A : Carrier) (B C : ℕ → Carrier) :
      (parseGraph A B C d s).val.Evalb ![(1 : M),z] ↔ Parses A B C d s z := by
    by_cases h : Parses A B C d s z <;> simp [h]
  calc
    _ ↔ (parseGraph V σ π d s).val.Evalb ![(1 : M),z] := (one V σ π).symm
    _ ↔ (parseGraph W τ ρ d s).val.Evalb ![(1 : M),z] := by rw [parseGraph_signature V σ π d W τ ρ s]
    _ ↔ _ := one W τ ρ

/-- Admitting every numerical label turns the two parser conditions into the printed carrier. -/
theorem unrestricted_carrier_iff_parses (s : Bool) (z : M) :
    let A := NamedPostfixEncoding.variableCarrier
    let symbols := fun _ : ℕ => A
    (printedCarrier d A symbols symbols s).val.Evalb ![z] ↔ Parses A symbols symbols d s z := by
  let A := NamedPostfixEncoding.variableCarrier
  let symbols := fun _ : ℕ => A
  refine ⟨parses_of_member A symbols symbols d s z, fun h => ?_⟩
  have hc : (printedCoefficients A symbols symbols d).val.Evalb ![z] := by
    apply (printedCoefficients_iff A symbols symbols d z).mpr
    intro i hi
    obtain ⟨c, _, l, he⟩ := (recordTest_iff (all d) (ExponentialLists.entry z i)).mp (h.1 i hi)
    refine ⟨c, l, he, ?_⟩
    cases c <;> simp [Allowed, symbols, A, NamedPostfixEncoding.variableCarrier]
  exact (printedCarrier_eval d A symbols symbols s z).mpr
    ⟨hc, (Postfix.carrier_eval s _ _ _).mpr ⟨toWord_coefficients A symbols symbols d z hc, h.2⟩⟩

theorem tagGraph_signature (W : Carrier) (τ ρ : ℕ → Carrier) :
    tagGraph V σ π d = tagGraph W τ ρ d := by
  simp only [tagGraph,parseGraph_signature V σ π d W τ ρ,
    NumericalArithmetic.Algorithms.substitutionFreeForGraph_signature V W σ τ π ρ d]

theorem tag_signature (W : Carrier) (τ ρ : ℕ → Carrier) (x t z : M) :
    tag V σ π d x t z = tag W τ ρ d x t z := by
  have h := (tagGraph_eval V σ π d (tag V σ π d x t z) x t z).mpr rfl
  rw [tagGraph_signature V σ π d W τ ρ] at h
  exact (tagGraph_eval W τ ρ d _ x t z).mp h

theorem tag_one_iff_success_on_parsed (x t z : M)
    (ht : Parses V σ π d false t) (hz : Parses V σ π d true z) :
    tag V σ π d x t z = 1 ↔
      π₂ (substitutionResult V σ π d x (toPolynomialWord d t) (toPolynomialWord d z)) = 1 := by
  let A := NamedPostfixEncoding.variableCarrier
  let symbols := fun _ : ℕ => A
  have mt := (unrestricted_carrier_iff_parses d false t).mpr
    ((parses_signature V σ π d A symbols symbols false t).mp ht)
  have mz := (unrestricted_carrier_iff_parses d true z).mpr
    ((parses_signature V σ π d A symbols symbols true z).mp hz)
  rw [tag_signature V σ π d A symbols symbols x t z,
    NumericalArithmetic.Algorithms.substitutionResult_signature V A σ symbols π symbols d x
      (toPolynomialWord d t) (toPolynomialWord d z)]
  exact tag_one_iff_success_on_carriers A symbols symbols d x t z mt mz

def tagFailureSentence : ArithmeticSentence :=
  let G := tagGraph V σ π d
  let T := parseGraph V σ π d false
  let F := parseGraph V σ π d true
  “∀ x t z b, !G.val b x t z → (!T.val 0 t ∨ !F.val 0 z) → b = 0”

theorem tag_failure_PA : 𝗣𝗔 ⊢ tagFailureSentence V σ π d := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff]
  suffices ∀ x t z : M, (¬ Parses V σ π d false t ∨ ¬ Parses V σ π d true z) →
      tag V σ π d x t z = 0 by
    simpa [tagFailureSentence] using this
  exact tag_on_ill_formed_input V σ π d

def tagSuccessSentence : ArithmeticSentence :=
  let G := tagGraph V σ π d
  let T := printedCarrier d V σ π false
  let F := printedCarrier d V σ π true
  let W := toWordGraph d
  let A := substitutionFreeForGraph V σ π d
  “∀ x t z u v b a, !T.val t → !F.val z → !W.val u t → !W.val v z →
    !G.val b x t z → !A.val a x u v → b = a”

theorem tag_success_PA : 𝗣𝗔 ⊢ tagSuccessSentence V σ π d := by
  apply complete.{0} 𝗣𝗔
  intro M _ _
  rw [models_iff]
  simp [tagSuccessSentence]
  rintro x t z _ _ _ _ ht hz rfl rfl rfl rfl
  exact tag_on_carriers V σ π d x t z ht hz

end CategoricalEssentialIncompleteness.V46.PrintedSubstitutionTag
