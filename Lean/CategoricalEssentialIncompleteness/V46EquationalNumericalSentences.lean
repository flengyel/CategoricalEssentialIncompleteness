/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46EquationalNumericalDiagonal
public import CategoricalEssentialIncompleteness.V46NumericalArithmeticIncompleteness

/-! # Numerical arithmetic sentences in the exponential list numbering

The numerical sentence object consists of the words accepted by the
sentence parser. Its negation appends the negation record and its numeral
substitution writes the sentence of Lemma 8.1. The numerical conclusion
of a proof takes its values in this same object.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness

namespace CategoricalEssentialIncompleteness.V46.EquationalNumericalSentences
open NamedArithmeticSignature SyntacticPredicates ArithmeticWordCodes SyntaxLabelRecords NumericalArithmetic
open KleeneEquational.PrimeCoordinates KleeneComputation.DiagonalProofBounds
local notation "G" => OriginalTrace.graph
local notation "Q" => NumericalTuples.splitComparison

def sentence : NumericalTuples.Object := ⟨1, SentenceCodes, sentenceCodes_computable.to_re⟩

def write : ProofImage.sentenceObject ⟶ sentence where
  toFun s := ⟨fromPolynomialWord (M := ℕ) bound s.val,
    (ArithmeticWordSentences.predicate_standard _).mp ((ArithmeticWordSentences.predicate_eval (M := ℕ) _).mpr ⟨s.val, s.property, rfl⟩)⟩
  represented := ⟨fun w => Part.some (fromPolynomialWord (M := ℕ) bound w), (fromWord_primrec bound).to_comp.partrec, fun _ => rfl⟩

def read : sentence ⟶ ProofImage.sentenceObject where
  toFun s := ⟨toPolynomialWord (M := ℕ) bound s.val, by
    obtain ⟨ψ, hψ, hw⟩ := (mem_sentenceCodes_iff s.val).mp s.property
    change ArithmeticIndexedAxioms.sentencePredicate.val.Evalb (M := ℕ) ![toPolynomialWord (M := ℕ) bound s.val]
    rw [← hw, read_word]
    exact (ArithmeticIndexedPAEnumeration.sentence_formulaCode ψ).mpr hψ⟩
  represented := ⟨fun z => Part.some (toPolynomialWord (M := ℕ) bound z), (toWord_primrec bound).to_comp.partrec, fun _ => rfl⟩

def sentenceIso : ProofImage.sentenceObject ≅ sentence where
  hom := write
  inv := read
  hom_inv_id := by
    apply NumericalTuples.Map.ext
    funext s
    exact Subtype.ext (ArithmeticWordSentences.read_written (M := ℕ) s.val s.property)
  inv_hom_id := by
    apply NumericalTuples.Map.ext
    funext s
    apply Subtype.ext
    obtain ⟨ψ, _, hw⟩ := (mem_sentenceCodes_iff s.val).mp s.property
    change fromPolynomialWord (M := ℕ) bound (toPolynomialWord (M := ℕ) bound s.val) = s.val
    rw [← hw, read_word]
    rfl

def negation : sentence ⟶ sentence where
  toFun s := ⟨negate s.val, (negate_mem_sentenceCodes _).mpr s.property⟩
  represented := ⟨fun s => Part.some (negate s), negate_primrec.to_comp.partrec, fun _ => rfl⟩

theorem negation_square : NumericalSentenceMorphisms.negation ≫ write = write ≫ negation := by
  apply NumericalTuples.Map.ext
  funext s
  apply Subtype.ext
  change fromPolynomialWord (M := ℕ) bound (NumericalSentenceMorphisms.negation.toFun s).val =
    negate (fromPolynomialWord (M := ℕ) bound s.val)
  obtain ⟨ψ, _, hw⟩ := (mem_sentenceCodes_iff (write.toFun s).val).mp (write.toFun s).property
  change word ψ = fromPolynomialWord (M := ℕ) bound s.val at hw
  have native : formulaCode ψ = s.val := by
    simpa only [read_word, ArithmeticWordSentences.read_written (M := ℕ) s.val s.property] using congrArg (toPolynomialWord (M := ℕ) bound) hw
  rw [NumericalSentenceMorphisms.negation_value, ← hw, ← native,
    NamedArithmeticProofSearch.negationWord_formulaCode, negate_formula]
  rfl

variable (d : ℕ)
local notation "Θ" => ArithmeticWordSentences.thetaWord G d

def substitution : NumericalSentenceMorphisms.omega ⟶ sentence where
  toFun x := ⟨(Θ) x.val, (word_mem_sentenceCodes _).mpr (instance_word G d x.val).2⟩
  represented := ⟨fun n => Part.some ((Θ) n), (EquationalWordInseparability.theta_primrec d).to_comp.partrec, fun _ => rfl⟩

theorem substitution_square :
    NumericalSentenceMorphisms.theta (namedAlpha G d) (free_variables G d) ≫ write = substitution d := by
  apply NumericalTuples.Map.ext
  funext x
  apply Subtype.ext
  change fromPolynomialWord (M := ℕ) bound ((NumericalSentenceMorphisms.theta (namedAlpha G d) (free_variables G d)).toFun
    (NumericalSentenceMorphisms.omegaPoint x.val)).val = (Θ) x.val
  rw [NumericalSentenceMorphisms.theta_value]
  exact congrArg (fromPolynomialWord (M := ℕ) bound) (instance_word G d x.val).1

abbrev S := (Q).obj sentence
def nu : S ⟶ S := (Q).map negation
def theta : ClassicalPrograms.parameterObject ⟶ S := Incompleteness.omegaIso.hom ≫ (Q).map (substitution d)
theorem nu_total : isTotal nu := Incompleteness.numericalQ_total _
theorem theta_total : isTotal (theta d) := isTotal_comp (iso_total Incompleteness.omegaIso) (Incompleteness.numericalQ_total _)

theorem nu_graph (s w : ℕ) : w ∈ ClassicalPrograms.J.map nu.hom s ↔ s ∈ SentenceCodes ∧ w = negate s := by
  rw [nu, Incompleteness.numericalQ_graph]
  constructor
  · rintro ⟨x, hx, hw⟩
    change x.val = s at hx
    change negate x.val = w at hw
    exact ⟨hx ▸ x.property, hx ▸ hw.symm⟩
  · rintro ⟨hs, rfl⟩
    exact ⟨⟨s, hs⟩, rfl, rfl⟩

theorem theta_graph (n w : ℕ) : w ∈ ClassicalPrograms.J.map (theta d).hom n ↔ w = (Θ) n := by
  rw [show (theta d).hom = ((Q).map (substitution d)).hom from Category.id_comp _, Incompleteness.numericalQ_graph]
  constructor
  · rintro ⟨x, hx, hw⟩
    change x.val = n at hx
    change (Θ) x.val = w at hw
    exact hx ▸ hw.symm
  · rintro rfl
    exact ⟨NumericalSentenceMorphisms.omegaPoint n, rfl, rfl⟩

def conclusion (A : Carrier) : SentenceProofCodes.object A ⟶ sentence := ProofComparison.conclusion A ≫ write
def theoremIdem (A : Carrier) : Idem S := Ranges.range ((Q).map (conclusion A))

private theorem written_range {X : NumericalTuples.Object} (f : X ⟶ ProofImage.sentenceObject) :
    ClassicalPrograms.splitSupport (Ranges.range ((Q).map (f ≫ write))) =
      fromPolynomialWord (M := ℕ) bound '' ClassicalPrograms.splitSupport (Ranges.range ((Q).map f)) := by
  rw [Incompleteness.numericalQ_range_support, Incompleteness.numericalQ_range_support]
  ext w
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨_, ⟨p, rfl⟩, hp⟩
  · rintro ⟨v, ⟨p, rfl⟩, hw⟩
    exact ⟨p, hw⟩

theorem theorem_support (A : Carrier) : ClassicalPrograms.splitSupport (theoremIdem A) = theoremCodes A := by
  unfold theoremIdem conclusion theoremCodes
  rw [written_range]
  apply congrArg (Set.image (fromPolynomialWord (M := ℕ) bound))
  exact Incompleteness.theorem_support A

theorem extension_conclusion (A : Carrier) (hA : ContainsPA A) :
    Incompleteness.sentenceExtension A hA ≫ conclusion A = conclusion Incompleteness.paAxioms := by
  rw [conclusion, ← Category.assoc, Incompleteness.sentenceExtension_literal]
  rfl

theorem pa_theorems_le (A : Carrier) (hA : ContainsPA A) :
    theoremIdem Incompleteness.paAxioms ≤ theoremIdem A := by
  have h := (congrArg (Q).map (extension_conclusion A hA)).symm.trans ((Q).map_comp _ _)
  unfold theoremIdem
  rw [h]
  exact Ranges.precomp_le _ _

end CategoricalEssentialIncompleteness.V46.EquationalNumericalSentences
