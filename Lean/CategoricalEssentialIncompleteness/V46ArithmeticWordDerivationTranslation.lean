/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46ArithmeticWordConclusion
public import CategoricalEssentialIncompleteness.V46InferenceTranslation

/-! # Changing sentence coordinates in an indexed arithmetic derivation

In Proposition 8.5 the same index tests each additional axiom in its printed
word coding. The conversion on axiom labels extends to finite derivations by
initiality in each direction. Both conversions commute with the conclusion
morphism and carry the logical rules with their ordered premises. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits

namespace CategoricalEssentialIncompleteness.V46.ArithmeticWordDerivationTranslation
open NamedArithmeticSignature SyntacticPredicates SyntacticLists SyntaxLabelRecords
open KleeneEquational KleeneEquational.PrimeCoordinates
open ArithmeticWordAxiomFibers ArithmeticWordDerivationFamily
variable (G : 𝚺₁.Semisentence 3) (agree : 𝗣𝗔 ⊢ ChosenTrace.agreement G) (e : ℕ)
local notation "J" => realization 𝗣𝗔
local notation "A" => ArithmeticIndexedPAEnumeration.axiomCodes
local notation "idx" => historyIndex (ArithmeticWordSelector.programOnWords G) e
local notation "Γ" => ArithmeticWordSelector.gamma G e
local notation "σ" => ArithmeticWordSentences.sentenceIso

def axiomGraph : FailureOfComposition.ProofSearch.Graph :=
  let a := Γ
  let w := fromWordGraph bound
  .mkSigma “x y. !a.val x ∧ !w.val y x”

theorem axiomGraph_eval {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x y : M) :
    (axiomGraph G e).val.Evalb ![x,y] ↔ (Γ).val.Evalb ![x] ∧ y = fromPolynomialWord bound x := by
  simp [axiomGraph]

def axiomWriting : GraphMorphism 𝗣𝗔 (Γ) (fiber G e) where
  graph := axiomGraph G e
  support := by
    apply complete.{0} 𝗣𝗔
    intro M _ _
    rw [models_iff,supportSentence_eval]
    intro x y h
    obtain ⟨hx,hy⟩ := (axiomGraph_eval G e x y).mp h
    exact ⟨hx,(fiber_eval G e y).mpr ((ArithmeticWordSelector.axiom_fiber G agree e y).mpr ⟨x,hx,hy⟩)⟩
  total := by
    apply complete.{0} 𝗣𝗔
    intro M _ _
    rw [models_iff,totalSentence_eval]
    intro x hx
    exact ⟨_,(axiomGraph_eval G e x _).mpr ⟨hx,rfl⟩,fun y hy => ((axiomGraph_eval G e x y).mp hy).2⟩

theorem axiomWriting_value (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (x : Obj 𝗣𝗔 M (Γ)) :
    ((F 𝗣𝗔 M).map (representedArrow 𝗣𝗔 (axiomWriting G agree e)) x).val = fromPolynomialWord bound x.val :=
  ((axiomGraph_eval G e _ _).mp (PredicateInterpretation.value_graph 𝗣𝗔 M (axiomWriting G agree e) x)).2

def axiomIso : Iso (C := PredicateCategory 𝗣𝗔) (Γ) (fiber G e) := by
  apply PredicateInterpretation.isoOfModelsBijective 𝗣𝗔 (axiomWriting G agree e)
  intro M _ _
  have read (x : Obj 𝗣𝗔 M (Γ)) := ArithmeticWordSentences.read_written x.val
    ((ArithmeticIndexedAxioms.fiberAxioms_eval M (A) (idx) x.val).mp x.property).1
  constructor
  · intro x y h
    apply Subtype.ext
    have h' := congrArg (toPolynomialWord bound) ((axiomWriting_value G agree e M x).symm.trans
      ((congrArg Subtype.val h).trans (axiomWriting_value G agree e M y)))
    simpa only [read x,read y] using h'
  · intro y
    obtain ⟨x,hx,hy⟩ := (ArithmeticWordSelector.axiom_fiber G agree e y.val).mp
      ((fiber_eval G e y.val).mp y.property)
    exact ⟨⟨x,hx⟩,Subtype.ext ((axiomWriting_value G agree e M _).trans hy.symm)⟩

theorem axiom_square : (axiomIso G agree e).hom ≫ fiberInclusion G e =
    ArithmeticIndexedFibers.fiberSentencePredicate (A) (idx) ≫ (σ).hom := by
  apply PredicateInterpretation.jointly_faithful 𝗣𝗔
  intro M _ _
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  simp only [Functor.map_comp_apply, fiberInclusion,PredicateInterpretation.map_inclusion_val]
  change ((F 𝗣𝗔 M).map (representedArrow 𝗣𝗔 (axiomWriting G agree e)) x).val =
    ((F 𝗣𝗔 M).map (representedArrow 𝗣𝗔 ArithmeticWordSentences.write) _).val
  rw [axiomWriting_value,ArithmeticWordSentences.write_value,ArithmeticIndexedFibers.fiberSentence_value]

section Rules
universe u v
variable {D : Type u} [Category.{v} D] [Regular D] [HasFiniteCoproducts D]
variable {L V X Y S₁ S₂ A₁ A₂ : D}
variable {l : L ⟶ X} {l' : L ⟶ Y} {j : S₁ ⟶ X} {j' : S₂ ⟶ Y}
variable {a : A₁ ⟶ S₁} {a' : A₂ ⟶ S₂} {g : V ⨯ X ⟶ X} {g' : V ⨯ Y ⟶ Y}
variable {h : X ⨯ X ⟶ X} {h' : Y ⨯ Y ⟶ Y}

def translate (f : X ⟶ Y) (s : S₁ ⟶ S₂) (b : A₁ ⟶ A₂)
    (hl : l ≫ f = l') (hj : j ≫ f = s ≫ j') (ha : b ≫ a' = a ≫ s)
    (hg : prod.map (𝟙 V) f ≫ g' = g ≫ f) (hh : prod.map f f ≫ h' = h ≫ f) :
    RulePresentation.Translation (firstOrderRules l j a g h) (firstOrderRules l' j' a' g' h') where
  formula := f
  map := Fin.cases (coprod.map (𝟙 L) b)
    (Fin.cases (prod.map (𝟙 V) f) (Fin.cases (prod.map f f) (fun i => Fin.elim0 i)))
  premises i := by
    fin_cases i
    · exact terminal.hom_ext _ _
    · exact prod.map_snd _ _
    · change prod.map f f ≫ prod.lift prod.fst h' = prod.lift prod.fst h ≫ prod.map f f
      apply prod.hom_ext <;> simp [hh]
  conclusion i := by
    fin_cases i
    · change coprod.map (𝟙 L) b ≫ coprod.desc l' (a' ≫ j') = coprod.desc l (a ≫ j) ≫ f
      apply coprod.hom_ext
      · simp [hl]
      · simp only [coprod.inr_map_assoc,coprod.inr_desc_assoc,coprod.inr_desc,Category.assoc]
        rw [← Category.assoc,ha,Category.assoc,hj]
    · exact hg
    · exact prod.map_snd _ _
end Rules

local notation "oldRules" => ArithmeticIndexedFibers.singleRules (A) (idx)
local notation "oldAlg" => ArithmeticIndexedFibers.individualAlgebra (A) (idx)
local notation "oldInitial" => ArithmeticIndexedFibers.individualInitial (A) (idx)
local notation "s" => CategoryTheory.Functor.mapIso (J) (σ)
local notation "b" => CategoryTheory.Functor.mapIso (J) (axiomIso G agree e)

theorem realized_axioms : (b).hom ≫ (J).map (fiberInclusion G e) =
    ArithmeticIndexedFibers.fiberAxioms (A) (idx) ≫ (s).hom := by
  simpa [Functor.map_comp,ArithmeticIndexedFibers.fiberAxioms] using congrArg (fun k => (J).map k) (axiom_square G agree e)

theorem sentence_square_forward : ArithmeticIndexedFamily.sentenceInclusion ≫ formulaIso.hom =
    (s).hom ≫ sentenceInclusion := by simp [sentenceInclusion]

theorem sentence_square_backward : sentenceInclusion ≫ formulaIso.inv =
    (s).inv ≫ ArithmeticIndexedFamily.sentenceInclusion := by simp [sentenceInclusion]

def forward : RulePresentation.Translation (oldRules) (fiberRules G e) :=
  translate formulaIso.hom (s).hom (b).hom rfl sentence_square_forward (realized_axioms G agree e)
    (by simp [generalization,← Category.assoc,prod.map_map])
    (by simp [implication,← Category.assoc,prod.map_map])

def backward : RulePresentation.Translation (fiberRules G e) (oldRules) :=
  translate formulaIso.inv (s).inv (b).inv (by simp [logical]) sentence_square_backward
    (by
      apply (cancel_epi (b).hom).mp
      rw [Iso.hom_inv_id_assoc, ← Category.assoc, realized_axioms G agree e,
        Category.assoc, Iso.hom_inv_id, Category.comp_id])
    (by simp [generalization]) (by simp [implication])

def forwardProof := (forward G agree e).sentenceMap _ _ (s).hom sentence_square_forward
  (oldAlg) (oldInitial) (individual G e)

def backwardProof := (backward G agree e).sentenceMap _ _ (s).inv sentence_square_backward
  (individual G e) (SyntacticDerivation.totalDerivationInitial 𝗣𝗔 (fiberRules G e)) (oldAlg)

theorem forward_conclusion : forwardProof G agree e ≫ individualConclusion G e =
    ArithmeticIndexedFibers.individualSentenceConclusion (A) (idx) ≫ (s).hom :=
  (forward G agree e).sentenceMap_conclusion _ _ _ _ _ _ _

theorem backward_conclusion : backwardProof G agree e ≫ ArithmeticIndexedFibers.individualSentenceConclusion (A) (idx) =
    individualConclusion G e ≫ (s).inv :=
  (backward G agree e).sentenceMap_conclusion _ _ _ _ _ _ _

end CategoricalEssentialIncompleteness.V46.ArithmeticWordDerivationTranslation
