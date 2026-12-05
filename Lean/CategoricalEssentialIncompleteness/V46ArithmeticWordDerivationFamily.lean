/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticWordAxiomFibers
public import CategoricalEssentialIncompleteness.V46ArithmeticIndexedFibers
public import CategoricalEssentialIncompleteness.V46PrintedSyntaxAlgebra

/-! # Numeral fibers of the derivation algebra on arithmetic word codes

Proposition 8.5 uses the sentence word itself in the indexed axiom test.
The nullary logical and enumerated labels, generalization, and the two
ordered premises of modus ponens determine the algebra comparison. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoryTheory CategoryTheory.Limits

namespace CategoricalEssentialIncompleteness.V46.ArithmeticWordDerivationFamily
open NamedArithmeticSignature SyntacticPredicates ArithmeticIndexedFibers
open ArithmeticWordAxiomFibers
local notation "J" => realization 𝗣𝗔
local notation "E₀" => ArithmeticIndexedAxioms.parameter
local notation "S" => ArithmeticWordSentences.object
local notation "V₀" => ArithmeticIndexedFamily.variableObject

abbrev formula : TotalSplit 𝗣𝗔 := (J).obj
  (SyntaxLabelRecords.printedCarrier bound variableSymbols functionSymbols relationSymbols true)

def formulaIso : ArithmeticIndexedFamily.formula ≅ formula :=
  (J).mapIso ((SyntacticSyntax.Postfix.plainCarrierIso 𝗣𝗔 true termPolynomial formulaPolynomial).symm ≪≫
    SyntaxLabelRecords.wordIso bound variableSymbols functionSymbols relationSymbols true 𝗣𝗔)

def logical := ArithmeticIndexedFamily.logical ≫ formulaIso.hom
def sentenceInclusion : (S) ⟶ formula :=
  ((J).mapIso ArithmeticWordSentences.sentenceIso).inv ≫ ArithmeticIndexedFamily.sentenceInclusion ≫ formulaIso.hom
def generalization : (V₀) ⨯ formula ⟶ formula :=
  prod.map (𝟙 (V₀)) formulaIso.inv ≫ ArithmeticIndexedFamily.generalization ≫ formulaIso.hom
def implication : formula ⨯ formula ⟶ formula :=
  prod.map formulaIso.inv formulaIso.inv ≫ ArithmeticIndexedFamily.implication ≫ formulaIso.hom

variable (G : 𝚺₁.Semisentence 3)

def rules := ArithmeticIndexedRules.rules (E₀) logical sentenceInclusion (axiomArrow G) generalization implication
def algebra := SyntacticDerivation.totalDerivationAlgebra 𝗣𝗔 (rules G)
def initial : IsInitial (algebra G) := SyntacticDerivation.totalDerivationInitial 𝗣𝗔 (rules G)
def sentenceConclusion : pullback (algebra G).a.hom (prod.map (𝟙 (E₀)) sentenceInclusion) ⟶ (E₀) ⨯ (S) :=
  pullback.snd _ _

theorem least_formula_theory :
    ClosedUnder (rules G).inference (image.ι (algebra G).a.hom) ∧
      ∀ {U : TotalSplit 𝗣𝗔} (m : U ⟶ (E₀) ⨯ formula) [Mono m], ClosedUnder (rules G).inference m →
        ∃ w : image (algebra G).a.hom ⟶ U, w ≫ m = image.ι (algebra G).a.hom :=
  (rules G).least_theorem_subobject _ (initial G)

theorem sentence_theory : imageSubobject (sentenceConclusion G) =
    (Subobject.pullback (prod.map (𝟙 (E₀)) sentenceInclusion)).obj (imageSubobject (algebra G).a.hom) :=
  sentenceImage_subobject _ _

variable (e : ℕ)
def fiberRules := firstOrderRules logical sentenceInclusion ((J).map (fiberInclusion G e)) generalization implication
local notation "R" => rules G
local notation "Rₑ" => fiberRules G e
local notation "k" => fiberMap e

def ruleMap : ∀ n : Fin 3, (Rₑ).instances n ⟶ (R).instances n :=
  Fin.cases (coprod.map (k ArithmeticIndexedFamily.logicalParameters) ((J).map (embed G e)))
    (Fin.cases (k ((V₀) ⨯ formula)) (Fin.cases (k (formula ⨯ formula)) (fun i => Fin.elim0 i)))

def ruleData : RuleBaseChange.Data (k formula) (Rₑ) (R) where
  instanceMap := ruleMap G e
  conclusion n := by
    fin_cases n
    · exact binaryPullback (fiberMap_pullback e logical)
        ((numeral_square G e).paste_vert (fiberMap_pullback e sentenceInclusion))
    · exact fiberMap_pullback e generalization
    · exact fiberMap_pullback e (prod.snd : formula ⨯ formula ⟶ formula)
  premises n := by
    fin_cases n
    · exact terminal.hom_ext _ _
    · change prod.snd ≫ k formula = k ((V₀) ⨯ formula) ≫ prod.lift prod.fst (prod.snd ≫ prod.snd)
      simpa only [fiberMap,fiberMap_primitive,constantParameter] using
        (constantUnary (D := TotalSplit 𝗣𝗔) (E := (E₀)) (numeral e)
          (V := (V₀)) (F := formula))
    · change prod.lift prod.fst implication ≫ prod.map (k formula) (k formula) =
        k (formula ⨯ formula) ≫ prod.lift (prod.lift prod.fst (prod.snd ≫ prod.fst))
          (prod.lift prod.fst (prod.snd ≫ implication))
      simpa only [fiberMap,fiberMap_primitive,constantParameter] using constantBinary (numeral e) implication

def otherRules : RulePresentation (complement e ⨯ formula) 2 := parameterRules (R) (complementInclusion e)

def otherComparison : (R).inference ⋙ Over.pullback (complementMap e formula) ≅
    Over.pullback (complementMap e formula) ⋙ (otherRules G e).inference :=
  parameterInferenceComparisonAlong (R) (complementInclusion e)
    (familyParameterPreserving (E₀) logical sentenceInclusion (axiomArrow G) generalization implication)
    (complementMap e formula) (complementMap_primitive e formula)

def inferenceComparison : (R).inference ⋙ (sliceEquivalence e formula).functor ≅
    (sliceEquivalence e formula).functor ⋙ ((Rₑ).inference.prod (otherRules G e).inference) :=
  let i := RuleBaseChange.comparison _ _ _ (ruleData G e)
  let j := otherComparison G e
  NatIso.ofComponents (fun X => Iso.prod (i.app X) (j.app X))
    (by
      intro X Y f
      exact Prod.ext (i.hom.naturality f) (j.hom.naturality f))

def algebraEquivalence : Endofunctor.Algebra (R).inference ≌
    Endofunctor.Algebra (Rₑ).inference × Endofunctor.Algebra (otherRules G e).inference :=
  (AlgebraTransport.equivalence (sliceEquivalence e formula) (inferenceComparison G e)).trans
    (ArithmeticIndexedAlgebraSplit.equivalence (Rₑ).inference (otherRules G e).inference)

def fiberAlgebra : Endofunctor.Algebra (Rₑ).inference := ((algebraEquivalence G e).functor.obj (algebra G)).1

theorem fiber_carrier : (fiberAlgebra G e).a = (Over.pullback (k formula)).obj (algebra G).a := rfl

def fiberInitial : IsInitial (fiberAlgebra G e) :=
  ArithmeticIndexedAlgebraSplit.productInitialFirst _
    (IsInitial.isInitialObj (algebraEquivalence G e).functor (algebra G) (initial G))

def individual : Endofunctor.Algebra (Rₑ).inference := SyntacticDerivation.totalDerivationAlgebra 𝗣𝗔 (Rₑ)
def fiberIso : individual G e ≅ fiberAlgebra G e :=
  (SyntacticDerivation.totalDerivationInitial 𝗣𝗔 (Rₑ)).uniqueUpToIso (fiberInitial G e)

def treeIso : (individual G e).a.left ≅ pullback (algebra G).a.hom (k formula) :=
  (Over.forget formula).mapIso ((Endofunctor.Algebra.forget (Rₑ).inference).mapIso (fiberIso G e))

theorem treeIso_conclusion : (treeIso G e).hom ≫ pullback.snd (algebra G).a.hom (k formula) =
    (individual G e).a.hom := Over.w (fiberIso G e).hom.f

def treeMap := (treeIso G e).hom ≫ pullback.fst (algebra G).a.hom (k formula)

theorem tree_square : IsPullback (treeMap G e) (individual G e).a.hom (algebra G).a.hom (k formula) := by
  apply IsPullback.of_iso_pullback ?_ (treeIso G e) rfl (treeIso_conclusion G e)
  constructor
  change ((treeIso G e).hom ≫ pullback.fst (algebra G).a.hom (k formula)) ≫ (algebra G).a.hom = _
  rw [Category.assoc,pullback.condition,← Category.assoc,treeIso_conclusion]

def individualConclusion : pullback (individual G e).a.hom sentenceInclusion ⟶ (S) := pullback.snd _ _

private theorem outer : IsPullback
    (pullback.fst (individual G e).a.hom sentenceInclusion ≫ treeMap G e) (individualConclusion G e)
    (algebra G).a.hom (k (S) ≫ prod.map (𝟙 (E₀)) sentenceInclusion) := by
  rw [fiberMap_natural]
  exact (IsPullback.of_hasPullback (individual G e).a.hom sentenceInclusion).paste_horiz (tree_square G e)

def sentenceMap : pullback (individual G e).a.hom sentenceInclusion ⟶
    pullback (algebra G).a.hom (prod.map (𝟙 (E₀)) sentenceInclusion) := pullback.lift
  (pullback.fst (individual G e).a.hom sentenceInclusion ≫ treeMap G e)
  (individualConclusion G e ≫ k (S)) (by simpa only [Category.assoc] using (outer G e).w)

theorem sentence_square : IsPullback (sentenceMap G e) (individualConclusion G e) (sentenceConclusion G) (k (S)) := by
  have outer' : IsPullback (sentenceMap G e ≫ pullback.fst (algebra G).a.hom (prod.map (𝟙 (E₀)) sentenceInclusion))
      (individualConclusion G e) (algebra G).a.hom (k (S) ≫ prod.map (𝟙 (E₀)) sentenceInclusion) := by
    simpa only [sentenceMap,pullback.lift_fst] using outer G e
  exact outer'.of_right (by
    change sentenceMap G e ≫ pullback.snd _ _ = _
    simp only [sentenceMap, pullback.lift_snd])
    (IsPullback.of_hasPullback (algebra G).a.hom (prod.map (𝟙 (E₀)) sentenceInclusion))

theorem sentenceTheory_fiber : imageSubobject (individualConclusion G e) =
    (Subobject.pullback (k (S))).obj (imageSubobject (sentenceConclusion G)) :=
  pullback_image (sentence_square G e)

end CategoricalEssentialIncompleteness.V46.ArithmeticWordDerivationFamily
