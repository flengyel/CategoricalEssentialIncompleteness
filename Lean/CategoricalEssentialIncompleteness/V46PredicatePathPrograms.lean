module
public import CategoricalEssentialIncompleteness.V46SyntacticLists

/-! # Program graphs of the two directions of a predicate isomorphism

Both programs have exactly the indicated source predicates. Their graphs
are converses in every arithmetic model of the presenting theory. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoryTheory CategoryTheory.Limits
open FailureOfComposition.ProofSearch FailureOfComposition.ConcreteEvaluator
open CategoricalEssentialIncompleteness.LocalConnectedness
namespace CategoricalEssentialIncompleteness.V46.PredicatePathPrograms
open SyntacticPredicates SyntacticLists
variable (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] {A B : PredicateCategory T}

def index (f : A ⟶ B) : ℕ := SyntacticSearch.searchIndex (chosenGraph T f).graph

theorem graph_uniform (f : A ⟶ B) :
    Uniform T (eventualGraph (index T f)) (chosenGraph T f).graph :=
  SyntacticSearch.search_uniform_of_functional T _ (chosenGraph T f).functional

theorem restricted (f : A ⟶ B) :
    T ⊢ “∀ x, !A.val x ↔ ∃ y, !(eventualGraph (index T f)).val x y” := by
  apply complete.{0} T
  intro M _ hM
  rw [models_iff]
  suffices ∀ x : M, A.val.Evalb ![x] ↔ ∃ y : M,(eventualGraph (index T f)).val.Evalb ![x,y] by simpa using this
  intro x
  simp only [SyntacticModel.uniform_model T M (graph_uniform T f)]
  exact ⟨fun h => ((chosenGraph T f).total_model M x h).exists,fun ⟨y,h⟩ => ((chosenGraph T f).support_model M x y h).1⟩

theorem converse (e : A ≅ B) : T ⊢ “∀ x y,
    !(eventualGraph (index T e.hom)).val x y ↔ !(eventualGraph (index T e.inv)).val y x” := by
  apply complete.{0} T
  intro M _ _
  rw [models_iff]
  suffices ∀ x y : M,(eventualGraph (index T e.hom)).val.Evalb ![x,y] ↔
      (eventualGraph (index T e.inv)).val.Evalb ![y,x] by simpa using this
  intro x y
  simp only [SyntacticModel.uniform_model T M (graph_uniform T _)]
  constructor
  · intro h
    obtain ⟨hx,hy⟩ := (chosenGraph T e.hom).support_model M x y h
    let p : Obj T M A := ⟨x,hx⟩
    let q : Obj T M B := ⟨y,hy⟩
    have he := (chosenGraph_map_iff T M e.hom p q).mp h
    apply (chosenGraph_map_iff T M e.inv q p).mpr
    rw [← he,← Functor.map_comp_apply,e.hom_inv_id,Functor.map_id_apply]
  · intro h
    obtain ⟨hy,hx⟩ := (chosenGraph T e.inv).support_model M y x h
    let p : Obj T M A := ⟨x,hx⟩
    let q : Obj T M B := ⟨y,hy⟩
    have he := (chosenGraph_map_iff T M e.inv q p).mp h
    apply (chosenGraph_map_iff T M e.hom p q).mpr
    rw [← he,← Functor.map_comp_apply,e.inv_hom_id,Functor.map_id_apply]

theorem value (f : A ⟶ B) (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* T] (x : Obj T M A) (y : Obj T M B) :
    (eventualGraph (index T f)).val.Evalb ![x.val,y.val] ↔ (F T M).map f x = y :=
  (SyntacticModel.uniform_model T M (graph_uniform T f) _ _).trans (chosenGraph_map_iff T M f x y)

end CategoricalEssentialIncompleteness.V46.PredicatePathPrograms
