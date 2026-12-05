module

public import CategoricalEssentialIncompleteness.V46SliceListPullbackComparison
public import CategoricalEssentialIncompleteness.V46RuleStackInitiality

/-! # Reindexing arbitrary choices of initial list algebras

The initiality comparison for paths of loops determines the comparison
for any other initial list algebra on the same alphabet.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.ListAlgebra.FunctorComparison
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [HasFiniteLimits C] [HasFiniteCoproducts C] [HasFiniteLimits D] [HasFiniteCoproducts D]
variable {K : C ⥤ D} {A : C} {B : D} {a : K.obj A ≅ B}
variable {L : ListAlgebra A} {M : ListAlgebra B} (c : FunctorComparison K a L M)

def sourceInitial (hL : IsInitial L.asAlgebra) (N : ListAlgebra A) (hN : IsInitial N.asAlgebra) :
    FunctorComparison K a N M := by
  let j := hN.uniqueUpToIso hL
  let e : N.carrier ≅ L.carrier := (Endofunctor.Algebra.forget _).mapIso j
  have hn : N.nil ≫ e.hom = L.nil := by
    have h := ListsFromSyntax.hom_nil j.hom
    simp only [ListsFromSyntax.nil_asAlgebra] at h
    exact h
  have hc : N.cons ≫ e.hom = prod.map (𝟙 A) e.hom ≫ L.cons := by
    have h := ListsFromSyntax.hom_cons j.hom
    simp only [ListsFromSyntax.cons_asAlgebra] at h
    exact h
  refine ⟨K.mapIso e ≪≫ c.words, ?_, ?_⟩
  · change K.map N.nil ≫ K.map e.hom ≫ c.words.hom = _
    rw [← K.map_comp_assoc, hn, c.nil]
  · change K.map N.cons ≫ K.map e.hom ≫ c.words.hom = _
    rw [← K.map_comp_assoc, hc, K.map_comp, Category.assoc, c.cons, ← Category.assoc,
      prodComparison_natural, Category.assoc, prod.map_map_assoc, K.map_id, Category.id_comp]
    rfl

variable {E : Type u} [Category.{v} E] [Regular E] [FinitaryExtensive E]
variable (lists : (X : E) → StableListAlgebra X)
local instance (Q : E) : Regular (Over Q) := RegularSlices.regular Q
local instance (Q : E) : FinitaryExtensive (Over Q) := RegularSlices.finitaryExtensive Q

/-- The carrier of any parameterized list algebra remains a list object
after applying the constant-family functor. -/
def constantLists (P X : E) (L : StableListAlgebra X) (M : StableListAlgebra (constantFamily P X)) :
    FunctorComparison (constantFamilyFunctor P) (Iso.refl _) L.algebra M.algebra :=
  (constant P L).ofInitial (L.stable P) M.algebra M.initial

/-- An arbitrary pullback preserves the list carrier and both constructors,
for any choices of initial lists in the two slices. -/
def pullbackLists {P Q : E} (g : Q ⟶ P) (X : Over P) (L : StableListAlgebra X)
    (M : StableListAlgebra ((Over.pullback g).obj X)) :
    FunctorComparison (Over.pullback g) (Iso.refl _) L.algebra M.algebra := by
  let E₀ := lists X.left
  let V₀ := lists P
  let b := SlicePathLists.pullbackAlphabet g X
  let N := RuleStackPaths.sliceLists lists Q (SlicePathLists.alphabet X.hom g)
  let c := SlicePathLists.pullbackListComparison g X E₀ V₀
  let h := c.sourceInitial (SlicePathLists.stable X E₀ V₀).initial L.algebra L.initial
  let k := (h.ofInitial (SlicePathLists.initial E₀ V₀ X.hom g) N.algebra N.initial).relabel b.symm M
  exact (show b ≪≫ b.symm = Iso.refl _ from Iso.ext (Iso.hom_inv_id b)) ▸ k

end CategoricalEssentialIncompleteness.V46.ListAlgebra.FunctorComparison
