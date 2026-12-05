module

public import CategoricalEssentialIncompleteness.V46SignedSupportSoundness
public import CategoricalEssentialIncompleteness.V46SignedFirstOrderIncompleteness
public import CategoricalEssentialIncompleteness.V46SyntaxFromParameterizedLists
public import CategoricalEssentialIncompleteness.V46EmptySpans

/-! # Signed theories in a regular extensive category with parameterized lists

For the signed presentation of Theorem 4.7, reindexing the initial rule
algebra permits induction with a list of atoms as parameter. This gives
Proposition 4.9 on any object with decidable equality. Corollary 4.8
assumes consistency on an arbitrary object of atoms.
-/

@[expose] public section
noncomputable section
universe v u
open CategoryTheory CategoryTheory.Limits CategoryTheory.RestrictionCategory
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.SignedFirstOrder
open FiniteSupportConsistency

section Total
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (A : D) → StableListAlgebra A) {V X : D}

/-- The actual proof algebra chosen for the signed axioms stays initial
over the object of lists of atom indices. -/
def initialOverLists (F : NullaryPresentations V) (a b : Subobject X) (L : StableListAlgebra X) :
    IsInitial (SignedSupportSoundness.parameterizedProofs F a b L) :=
  RuleStackBaseChange.constantInitial _ lists L.algebra.carrier _ (F.initial X (axioms F a b))

include lists in
/-- The positive and negative label tests imply truth of the conclusion
of every signed sentence derivation, with any parameter object. -/
theorem supportSoundFromLists (F : NullaryPresentations V) (a b : Subobject X)
    (L : StableListAlgebra X) (E : DecidableVariables X) (La : StableListAlgebra (a : D)) :
    SupportSound F a b L E La :=
  SignedSupportSoundness.supportSound F a b L E La (lists (b : D)) (initialOverLists lists F a b L)

variable (V : D) (decV : DecidableVariables V)
local notation "F" => TwoSortedSyntaxRules.nullaryFromLists lists V decV

/-- The generated signed theory is the greatest lower bound of all closed
sentence subobjects containing the signed axioms. -/
theorem theory_isGLB (a b : Subobject X) :
    IsGLB {U : Subobject ((F).presentation X).syntaxData.sentenceObject |
      axioms F a b ≤ U ∧ FirstOrderReflection.generated ((F).presentation X).proofs U = U}
      (theory F a b).val := by
  apply IsLeast.isGLB
  refine ⟨⟨FirstOrderReflection.extensive ((F).presentation X).proofs _, (theory F a b).property⟩, ?_⟩
  intro U h
  exact (FirstOrderReflection.generated_le_iff ((F).presentation X).proofs ((F).presentation X).initial
    (axioms F a b) ⟨U, h.2⟩).mpr h.1

/-- Corollary 4.8 in terms of complementary subobjects of the atom object. -/
theorem essential_incomplete_iff_no_subobject_separator (a b : Subobject X) (hd : a ⊓ b = ⊥)
    (hc : ((F).presentation X).Consistent (theory F a b).val) :
    ((F).presentation X).EssentiallyIncomplete (theory F a b) ↔
      ¬ ∃ c n : Subobject X, IsCompl c n ∧ a ≤ c ∧ b ≤ n := by
  apply (essential_incomplete_iff_subobject_inseparable F a b hd hc).trans
  constructor
  · rintro ⟨_, h⟩ ⟨c, n, hn, ha, hb⟩
    exact h ⟨⟨c, n, hn⟩, ha, hb⟩
  · intro h
    refine ⟨hd, ?_⟩
    rintro ⟨p, ha, hb⟩
    exact h ⟨p.positive, p.negative, p.complementary, ha, hb⟩

/-- Proposition 4.9 for the presentation constructed in Theorem 4.7. -/
theorem consistent_and_essential_incomplete_iff (decX : DecidableVariables X)
    (a b : Subobject X) (hd : a ⊓ b = ⊥) :
    ((F).presentation X).Consistent (theory F a b).val ∧
      (((F).presentation X).EssentiallyIncomplete (theory F a b) ↔ SubobjectInseparable a b) :=
  SignedSupportSoundness.signedTheory F a b (lists X) decX (lists (a : D)) (lists (b : D))
    (initialOverLists lists F a b (lists X)) hd

end Total

section Restriction
open RestrictionSubobjects
variable {C : Type u} [Category.{v} C] [RestrictionCategory C] [Splits C]
variable [Regular (Tot C)] [FinitaryExtensive (Tot C)] (inverses : MonoInverses C)
variable (lists : (A : Tot C) → StableListAlgebra A) (V : Tot C) (decV : DecidableVariables V)
variable {X : Tot C}
local notation "F" => TwoSortedSyntaxRules.nullaryFromLists lists V decV
local notation "Insep" => @Inseparable C _ _ (zerosOfMonoInverses inverses)
  (restrictionZeroOfMonoInverses inverses) (domainJoins inverses) X.obj

/-- Corollary 4.8 with the restriction zero and domain joins induced by the
total monomorphisms and their partial inverses. -/
theorem essential_incomplete_iff_inseparable_from_lists (a b : Subobject X) (hd : a ⊓ b = ⊥)
    (hc : ((F).presentation X).Consistent (theory F a b).val) :
    ((F).presentation X).EssentiallyIncomplete (theory F a b) ↔
      Insep (domain inverses a) (domain inverses b) := by
  let _ := zerosOfMonoInverses inverses
  let _ := restrictionZeroOfMonoInverses inverses
  let _ := domainJoins inverses
  exact essential_incomplete_iff_inseparable inverses F a b hd hc

/-- Proposition 4.9 for the restriction domains of the two given subobjects. -/
theorem consistent_and_essential_incomplete_iff_inseparable (decX : DecidableVariables X)
    (a b : Subobject X) (hd : a ⊓ b = ⊥) :
    ((F).presentation X).Consistent (theory F a b).val ∧
      (((F).presentation X).EssentiallyIncomplete (theory F a b) ↔
        Insep (domain inverses a) (domain inverses b)) := by
  have hc := (consistent_and_essential_incomplete_iff lists V decV decX a b hd).1
  exact ⟨hc, essential_incomplete_iff_inseparable_from_lists inverses lists V decV a b hd hc⟩

end Restriction
end CategoricalEssentialIncompleteness.V46.SignedFirstOrder
