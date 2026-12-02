/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxWordRecoding
public import CategoricalEssentialIncompleteness.V46SyntaxRecordCarriers

/-! # The finite record predicates and word bijections in Proposition 6.5 -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open FailureOfComposition.CodedObjectMembership
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding Constructor

variable {d : ℕ} (V : Carrier) (σ π : ℕ → Carrier)
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def labelCarrier : Constructor d → Carrier
  | .variableName | .quantifier => V
  | .functionSymbol k => σ k
  | .relationSymbol k => π k
  | _ => .mkSigma “x. 0 = 0”

def recordCase (c : Constructor d) : Carrier := let L := labelCarrier V σ π c
  let R := (printed c .input).graph
  .mkSigma “r. ∃ l, !R.val r l ∧ !L.val l”

def records : List (Constructor d) → Carrier
  | [] => .mkSigma “r. 0 ≠ 0”
  | c :: rest => let C := recordCase V σ π c; let O := records rest
    .mkSigma “r. !C.val r ∨ !O.val r”

theorem records_eval (cs : List (Constructor d)) (r : M) :
    (records V σ π cs).val.Evalb ![r] ↔
      ∃ c ∈ cs, ∃ l : M, r = c.record l ∧ Allowed V σ π c l := by
  have hl (c : Constructor d) (l : M) :
      (labelCarrier V σ π c).val.Evalb ![l] ↔ Allowed V σ π c l := by
    cases c <;> simp [labelCarrier,Allowed]
  induction cs with
  | nil => simp [records]
  | cons c cs ih =>
    have he : (records V σ π (c :: cs)).val.Evalb ![r] ↔
        (recordCase V σ π c).val.Evalb ![r] ∨ (records V σ π cs).val.Evalb ![r] := by
      simp [records]
    have hc : (recordCase V σ π c).val.Evalb ![r] ↔
        ∃ l : M, r = c.record l ∧ Allowed V σ π c l := by
      simp [recordCase,hl,RecordExpression.eval]
    refine he.trans ((or_congr hc ih).trans ?_)
    simp only [List.mem_cons]
    aesop

def toPolynomialWord (d : ℕ) (z : M) : M :=
  (toNative (all d)).map (ExponentialLists.decode z)

def fromPolynomialWord (d : ℕ) (w : M) : M :=
  ExponentialLists.encode ((fromNative (all d)).map w)

def toWordGraph (d : ℕ) : 𝚺₁.Semisentence 2 :=
  let D := ExponentialLists.decodeGraph; let R := (toNative (all d)).mapGraph
  .mkSigma “w z. ∃ a, !D.val a z ∧ !R.val w a”

def fromWordGraph (d : ℕ) : 𝚺₁.Semisentence 2 :=
  let E := ExponentialLists.encodeGraph; let R := (fromNative (all d)).mapGraph
  .mkSigma “z w. ∃ a, !R.val a w ∧ !E.val z a”

@[simp] theorem toWordGraph_eval (d : ℕ) (w z : M) :
    (toWordGraph d).val.Evalb ![w,z] ↔ w = toPolynomialWord d z := by
  simp [toWordGraph,toPolynomialWord]
@[simp] theorem fromWordGraph_eval (d : ℕ) (z w : M) :
    (fromWordGraph d).val.Evalb ![z,w] ↔ z = fromPolynomialWord d w := by
  simp [fromWordGraph,fromPolynomialWord]

theorem toWord_primrec (d : ℕ) : Primrec (toPolynomialWord (M := ℕ) d) :=
  (toNative (all d)).map_primrec.comp ExponentialLists.decode_primrec
theorem fromWord_primrec (d : ℕ) : Primrec (fromPolynomialWord (M := ℕ) d) :=
  ExponentialLists.encode_primrec.comp (fromNative (all d)).map_primrec

abbrev printedCoefficients (d : ℕ) := ExponentialLists.listCarrier (records V σ π (all d))
abbrev nativeCoefficients (d : ℕ) := coefficients (termShape V σ d) (formulaShape V π d)

theorem nativeCoefficients_iff (d : ℕ) (w : M) :
    (nativeCoefficients V σ π d).val.Evalb ![w] ↔
      ∀ i < len w, ∃ (c : Constructor d) (l : M), nth w i = c.polynomialRecord l ∧ Allowed V σ π c l := by
  rw [nativeCoefficients,coefficients,← FiniteSigmaOne.finite_membership_model,
    FiniteSigmaOne.allEntriesCondition_eval]
  simp only [recordCarrier_iff]

theorem printedCoefficients_iff (d : ℕ) (z : M) :
    (printedCoefficients V σ π d).val.Evalb ![z] ↔
      ∀ i < ExponentialLists.length z, ∃ (c : Constructor d) (l : M),
        ExponentialLists.entry z i = c.record l ∧ Allowed V σ π c l := by
  rw [printedCoefficients,ExponentialLists.listCarrier_eval]
  simp only [records_eval,mem_all,true_and]

theorem from_to (d : ℕ) (z : M) (hz : (printedCoefficients V σ π d).val.Evalb ![z]) :
    fromPolynomialWord d (toPolynomialWord d z) = z := by
  unfold fromPolynomialWord toPolynomialWord
  rw [RecordExpression.map_inverse_on_word,ExponentialLists.encode_decode]
  intro i hi
  obtain ⟨c,l,h,_⟩ := (printedCoefficients_iff V σ π d z).mp hz i hi
  change nth (ExponentialLists.decode z) i = c.record l at h
  rw [h,toNative_eval _ _ _ (mem_all c),fromNative_eval _ _ _ (mem_all c)]

theorem to_from (d : ℕ) (w : M) (hw : (nativeCoefficients V σ π d).val.Evalb ![w]) :
    toPolynomialWord d (fromPolynomialWord d w) = w := by
  unfold toPolynomialWord fromPolynomialWord
  rw [ExponentialLists.decode_encode]
  apply RecordExpression.map_inverse_on_word
  intro i hi
  obtain ⟨c,l,h,_⟩ := (nativeCoefficients_iff V σ π d w).mp hw i hi
  rw [h,fromNative_eval _ _ _ (mem_all c),toNative_eval _ _ _ (mem_all c)]

theorem fromWord_coefficients (d : ℕ) (w : M) (hw : (nativeCoefficients V σ π d).val.Evalb ![w]) :
    (printedCoefficients V σ π d).val.Evalb ![fromPolynomialWord d w] := by
  apply (printedCoefficients_iff V σ π d _).mpr
  intro i hi
  have hi' : i < len w := by simpa [fromPolynomialWord] using hi
  obtain ⟨c,l,h,hl⟩ := (nativeCoefficients_iff V σ π d w).mp hw i hi'
  exact ⟨c,l,by simp [fromPolynomialWord,RecordExpression.nth_map _ _ _ hi',h,
    fromNative_eval _ _ _ (mem_all c)],hl⟩

theorem toWord_coefficients (d : ℕ) (z : M) (hz : (printedCoefficients V σ π d).val.Evalb ![z]) :
    (nativeCoefficients V σ π d).val.Evalb ![toPolynomialWord d z] := by
  apply (nativeCoefficients_iff V σ π d _).mpr
  intro i hi
  have hi' : i < len (ExponentialLists.decode z) := by simpa [toPolynomialWord] using hi
  obtain ⟨c,l,h,hl⟩ := (printedCoefficients_iff V σ π d z).mp hz i hi'
  change nth (ExponentialLists.decode z) i = c.record l at h
  exact ⟨c,l,by rw [toPolynomialWord,RecordExpression.nth_map _ _ _ hi',h,
    toNative_eval _ _ _ (mem_all c)],hl⟩

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords
