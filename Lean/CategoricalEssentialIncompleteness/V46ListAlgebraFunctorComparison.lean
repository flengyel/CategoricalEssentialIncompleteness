module

public import CategoricalEssentialIncompleteness.V46ParameterizedGraphPaths
public import CategoricalEssentialIncompleteness.V46ListsFromSyntax
public import CategoricalEssentialIncompleteness.V46CategoricalSubstitutionIdentityParameters

/-! # Constructor comparisons for a functor preserving list algebras

A comparison identifies the alphabet and the list carrier and commutes
with nil and cons. An isomorphism of alphabets gives the corresponding
isomorphism on lists by applying it to each entry.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
namespace ListAlgebra

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [HasFiniteLimits C] [HasFiniteCoproducts C] [HasFiniteLimits D] [HasFiniteCoproducts D]

structure FunctorComparison (K : C ⥤ D) {A : C} {B : D} (a : K.obj A ≅ B)
    (L : ListAlgebra A) (M : ListAlgebra B) where
  words : K.obj L.carrier ≅ M.carrier
  nil : K.map L.nil ≫ words.hom = terminalComparison K ≫ M.nil
  cons : K.map L.cons ≫ words.hom =
    prodComparison K A L.carrier ≫ prod.map a.hom words.hom ≫ M.cons

namespace FunctorComparison
variable {K : C ⥤ D} {A : C} {B : D} {a : K.obj A ≅ B}
variable {L : ListAlgebra A} {M : ListAlgebra B} (c : FunctorComparison K a L M)

omit [HasFiniteCoproducts C] [HasFiniteCoproducts D] in
@[reassoc] theorem map_empty {U : C} :
    K.map (terminal.from U ≫ L.nil) ≫ c.words.hom = terminal.from _ ≫ M.nil := by
  rw [K.map_comp, Category.assoc, c.nil, ← Category.assoc]
  exact congrArg (· ≫ M.nil) (terminalIsTerminal.hom_ext _ _)

omit [HasFiniteCoproducts C] [HasFiniteCoproducts D] in
@[reassoc] theorem map_cons {U : C} (x : U ⟶ A) (w : U ⟶ L.carrier) :
    K.map (prod.lift x w ≫ L.cons) ≫ c.words.hom =
      prod.lift (K.map x ≫ a.hom) (K.map w ≫ c.words.hom) ≫ M.cons := by
  have h : K.map (prod.lift x w) ≫ prodComparison K A L.carrier = prod.lift (K.map x) (K.map w) := by
    apply prod.hom_ext <;> simp [← K.map_comp]
  rw [K.map_comp, Category.assoc, c.cons, ← Category.assoc, h]
  simp only [prod.lift_map_assoc]

/-- Composing a comparison with a morphism of initial list algebras
allows either choice of list object at the same alphabet. -/
def ofInitial (hM : IsInitial M.asAlgebra) (N : ListAlgebra B) (hN : IsInitial N.asAlgebra) :
    FunctorComparison K a L N := by
  let j := hM.uniqueUpToIso hN
  let e : M.carrier ≅ N.carrier := (Endofunctor.Algebra.forget _).mapIso j
  have hn : M.nil ≫ e.hom = N.nil := by
    have h := ListsFromSyntax.hom_nil j.hom
    simp only [ListsFromSyntax.nil_asAlgebra] at h
    exact h
  have hc : M.cons ≫ e.hom = prod.map (𝟙 B) e.hom ≫ N.cons := by
    have h := ListsFromSyntax.hom_cons j.hom
    simp only [ListsFromSyntax.cons_asAlgebra] at h
    exact h
  refine ⟨c.words ≪≫ e, ?_, ?_⟩
  · change K.map L.nil ≫ c.words.hom ≫ e.hom = _
    rw [← Category.assoc, c.nil, Category.assoc, hn]
  · change K.map L.cons ≫ c.words.hom ≫ e.hom = _
    rw [← Category.assoc, c.cons, Category.assoc, Category.assoc, hc, prod.map_map_assoc, Category.comp_id]
    rfl

end FunctorComparison
end ListAlgebra

namespace StableListAlgebra
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {A B : D} (L : StableListAlgebra A) (M : StableListAlgebra B)

/-- Relabelling by an alphabet isomorphism is invertible, including on empty lists. -/
def entriesIso (a : A ≅ B) : L.algebra.carrier ≅ M.algebra.carrier where
  hom := L.mapEntries M a.hom
  inv := M.mapEntries L a.inv
  hom_inv_id := by rw [mapEntries_comp, a.hom_inv_id, mapEntries_id]
  inv_hom_id := by rw [mapEntries_comp, a.inv_hom_id, mapEntries_id]

end StableListAlgebra

namespace ListAlgebra.FunctorComparison
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [Regular C] [FinitaryExtensive C] [Regular D] [FinitaryExtensive D]
variable {K : C ⥤ D} {A : C} {B : D} {a : K.obj A ≅ B}
variable {L : ListAlgebra A} {M : StableListAlgebra B} (c : ListAlgebra.FunctorComparison K a L M.algebra)

def relabel {B' : D} (b : B ≅ B') (N : StableListAlgebra B') : ListAlgebra.FunctorComparison K (a ≪≫ b) L N.algebra where
  words := c.words ≪≫ M.entriesIso N b
  nil := by
    change K.map L.nil ≫ c.words.hom ≫ M.mapEntries N b.hom = _
    rw [← Category.assoc, c.nil, Category.assoc, StableListAlgebra.mapEntries_nil]
  cons := by
    change K.map L.cons ≫ c.words.hom ≫ M.mapEntries N b.hom = _
    rw [← Category.assoc, c.cons, Category.assoc, Category.assoc, StableListAlgebra.mapEntries_cons,
      prod.map_map_assoc]
    rfl

variable {C' : Type u} [Category.{v} C'] [Regular C'] [FinitaryExtensive C']
variable (P : C') {X : C'} (S : StableListAlgebra X)

def constant : ListAlgebra.FunctorComparison (constantFamilyFunctor P) (Iso.refl _)
    S.algebra (S.algebra.withParameters P) where
  words := Iso.refl _
  nil := by
    rw [ListsFromSyntax.nil_over, Iso.refl_hom, Category.comp_id, ← Category.assoc]
    have h : terminalComparison (constantFamilyFunctor P) = (ListsFromSyntax.unitIso P).inv := terminalIsTerminal.hom_ext _ _
    rw [h, Iso.inv_hom_id, Category.id_comp]
  cons := by
    rw [ListsFromSyntax.cons_over, Iso.refl_hom, Category.comp_id, Iso.refl_hom, prod.map_id_id, Category.id_comp,
      ← Category.assoc, SyntaxParameterChange.constant_prodComparison]
    symm
    exact congrArg (· ≫ _) (parameterStepIso P X S.algebra.carrier).hom_inv_id |>.trans (Category.id_comp _)

end ListAlgebra.FunctorComparison
end CategoricalEssentialIncompleteness.V46
