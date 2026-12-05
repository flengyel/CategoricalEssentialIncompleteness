/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46KleenePrintedProgramCategory
public import CategoricalEssentialIncompleteness.V46KleeneIndexedConclusionSearchPA
public import CategoricalEssentialIncompleteness.RestrictionFunctorEquivalences

/-! # The sentence morphism in the splitting of the normalized program category

The comparison of program morphisms preserves restrictions in both directions.
Its extension to the total categories of their splittings carries arithmetic
sentence words and numerical parameter points through the same natural
isomorphism.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.RestrictionCategory
open FailureOfComposition FailureOfComposition.TypedProgramCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.KleeneEquational.PrintedSentenceMorphism
open SyntacticPredicates PrimeCoordinates
open KleeneComputation.DiagonalProofBounds KleeneComputation.SignedSearch

abbrev Base (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] := PrintedObjectCoding.NormalizedCategory T
abbrev PrintedTotalSplit (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] :=
  WideSubcategory (isTotal (C := SplitObject (Base T)))

def splitEquivalence (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] :
    SplitObject (CodedProgramCategory T) ≌ SplitObject (Base T) :=
  splittingEquivalenceOfRestriction (PrintedObjectCoding.equivalence T)
    (PrintedObjectCoding.preserves_restrictions T) (PrintedObjectCoding.inverse_preserves_restrictions T)

def totalEquivalence (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] : TotalSplit T ≌ PrintedTotalSplit T :=
  let H : PreservesRestriction (PrintedObjectCoding.equivalence T).functor :=
    PrintedObjectCoding.preserves_restrictions T
  let h : PreservesRestriction (splitEquivalence T).functor := H.splitFunctor_rst
  h.totalEquivalence

abbrev comparison := totalEquivalence 𝗣𝗔
abbrev parameter := comparison.functor.obj ArithmeticIndexedAxioms.parameter
abbrev sentence := comparison.functor.obj ArithmeticIndexedAxioms.sentence
abbrev original := PredicateInterpretation.canonicalDomainFunctor 𝗣𝗔 ℕ
abbrev interpretation := comparison.inverse ⋙ original

def domainIso (X : TotalSplit 𝗣𝗔) : original.obj X ≅ interpretation.obj (comparison.functor.obj X) :=
  original.mapIso (comparison.unitIso.app X)

private theorem unit_at_point {C D : Type*} [Category C] [Category D] (E : C ≌ D) (F : C ⥤ Type)
    {X Y : C} (q : X ⟶ Y) (x : F.obj X) :
    (E.inverse ⋙ F).map (E.functor.map q) ((F.mapIso (E.unitIso.app X)).hom x) =
      (F.mapIso (E.unitIso.app Y)).hom (F.map q x) := by
  have h := congrArg F.map (E.unitIso.hom.naturality q)
  simp only [Functor.map_comp] at h
  exact ConcreteCategory.congr_hom h.symm x

theorem domain_natural {X Y : TotalSplit 𝗣𝗔} (q : X ⟶ Y) (x : original.obj X) :
    interpretation.map (comparison.functor.map q) ((domainIso X).hom x)=(domainIso Y).hom (original.map q x) :=
  unit_at_point comparison original q x

def point (e : ℕ) : interpretation.obj parameter :=
  (domainIso _).hom (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ e)

def word (s : interpretation.obj sentence) : ℕ := ((domainIso _).inv s).val.val

theorem word_at (q : ArithmeticIndexedAxioms.parameter ⟶ ArithmeticIndexedAxioms.sentence) (e : ℕ) :
    word (interpretation.map (comparison.functor.map q) (point e))=
      (original.map q (NamedArithmeticLiteralTotal.omegaPoint 𝗣𝗔 ℕ e)).val.val := by
  rw [point,domain_natural]
  simp [word]

/-- In the normalized presentation the total morphism has the prescribed sentence code
at every standard index, and the corresponding sentence is independent whenever the indexed theory is consistent. -/
theorem of_assignment (B : 𝚺₁.Semisentence 3) (d : ℕ) (n : ℕ → ℕ)
    (H : KleeneIndexedTheories.NativeSignedSearch.IndependentSentenceAssignment B d n) :
    ∃ q : parameter ⟶ sentence, (∀ e : ℕ, word (interpretation.map q (point e))=theta B d (n e)) ∧
      ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system
          (KleeneIndexedTheories.axioms B e)) →
        KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms B e)
          (word (interpretation.map q (point e))) := by
  obtain ⟨q,hq,hi⟩ := H
  exact ⟨comparison.functor.map q,fun e => (word_at q e).trans (hq e),
    fun e he => (word_at q e).symm ▸ hi e he⟩

theorem independent_sentences :
    ∃ q : parameter ⟶ sentence, (∀ e : ℕ, word (interpretation.map q (point e))=
        theta computationGraph IndexedConclusion.diagonalIndex
          (EquationalParameters.specialize IndexedConclusion.signedIndex e)) ∧
      ∀ e : ℕ, Entailment.Consistent (ArithmeticNamedProofConnectives.system
          (KleeneIndexedTheories.axioms computationGraph e)) →
        KleeneIndexedTheories.independentAt (KleeneIndexedTheories.axioms computationGraph e)
          (word (interpretation.map q (point e))) :=
  of_assignment _ _ _ IndexedConclusion.signed_assignment

end CategoricalEssentialIncompleteness.V46.KleeneEquational.PrintedSentenceMorphism
