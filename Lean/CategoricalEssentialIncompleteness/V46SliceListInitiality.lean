module

public import CategoricalEssentialIncompleteness.V46SliceListIdentity
public import CategoricalEssentialIncompleteness.V46ListsFromSyntax

/-! # Initiality of list algebras in a slice and after arbitrary base change

For a parameter over the base, paths of alphabet loops form an initial list
algebra on the pulled-back alphabet. Its universal morphism acts on the empty
value of the target algebra. A morphism preserving the two constructors
commutes with that action.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.SlicePathLists
open InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E P Q U : D} (L : StableListAlgebra E) (M : StableListAlgebra P) (p : E ⟶ P) (g : Q ⟶ P)

omit [FinitaryExtensive D] in
theorem consValue_hom (B C : ListAlgebra (alphabet p g)) (f : B.carrier ⟶ C.carrier)
    (hc : B.cons ≫ f = prod.map (𝟙 _) f ≫ C.cons) (e : U ⟶ E) (a : U ⟶ B.carrier.left) (h) :
    consValue p g B e a h ≫ f.left =
    consValue p g C e (a ≫ f.left) (by simpa [Over.w_assoc f] using h) := by
  let Z : Over Q := Over.mk (a ≫ B.carrier.hom)
  let α : Z ⟶ alphabet p g := Over.homMk (pullback.lift (a ≫ B.carrier.hom) e ((Category.assoc _ _ _).trans h.symm))
    (pullback.lift_fst _ _ _)
  let β : Z ⟶ B.carrier := Over.homMk a rfl
  have he : α.left ≫ pullback.snd g p = e := pullback.lift_snd _ _ _
  have hv : (β ≫ f).left = a ≫ f.left := rfl
  have hh : (prod.lift α β ≫ B.cons) ≫ f = prod.lift α (β ≫ f) ≫ C.cons := by
    rw [Category.assoc, hc, ← Category.assoc]
    congr 1
    apply prod.hom_ext <;> simp
  have left := consValue_lift p g B α β
  have right := consValue_lift p g C α (β ≫ f)
  calc
    _ = (prod.lift α β ≫ B.cons).left ≫ f.left := by
      apply congrArg (· ≫ f.left)
      exact (consValue_congr p g B he.symm rfl).trans left
    _ = (prod.lift α (β ≫ f) ≫ C.cons).left := congrArg Over.Hom.left hh
    _ = _ := right.symm.trans (consValue_congr p g C he hv)

omit [FinitaryExtensive D] in
theorem zeroValue_hom (B C : ListAlgebra (alphabet p g)) (f : B.carrier ⟶ C.carrier)
    (hz : B.nil ≫ f = C.nil) : zeroValue p g B ≫ f.left = zeroValue p g C := by
  change ((terminal.from (Over.mk (𝟙 Q)) ≫ B.nil) ≫ f).left = _
  rw [Category.assoc, hz]
  rfl

theorem fold_hom (B C : ListAlgebra (alphabet p g)) (f : B.carrier ⟶ C.carrier)
    (hz : B.nil ≫ f = C.nil) (hc : B.cons ≫ f = prod.map (𝟙 _) f ≫ C.cons) :
    fold L M p g B ≫ f = fold L M p g C := by
  apply Over.OverMorphism.ext
  change Action.evaluate L M (graphAction p g B) _ _ _ ≫ f.left =
    Action.evaluate L M (graphAction p g C) _ _ _
  have hf : f.left ≫ C.carrier.hom ≫ g = B.carrier.hom ≫ g := Over.w_assoc f g
  rw [Action.evaluate_map L M (graphAction p g B) (graphAction p g C) f.left hf (by
    intro Z e i hi
    simp only [graphAction_apply]
    exact consValue_hom p g B C f hc e i hi)]
  exact Action.evaluate_congr L M _ rfl (by rw [Category.assoc, zeroValue_hom _ _ B C f hz])

theorem fold_unique (B : ListAlgebra (alphabet p g)) (f : words L M p g ⟶ B.carrier)
    (hz : (algebra L M p g).nil ≫ f = B.nil)
    (hc : (algebra L M p g).cons ≫ f = prod.map (𝟙 _) f ≫ B.cons) : f = fold L M p g B := by
  have hh := fold_hom L M p g (algebra L M p g) B f hz hc
  rw [fold_self, Category.id_comp] at hh
  exact hh

/-- Initiality at every base morphism, against every algebra in that slice. -/
def initial : IsInitial (algebra L M p g).asAlgebra := by
  let foldTo (R : Endofunctor.Algebra (listFunctor (alphabet p g))) : (algebra L M p g).asAlgebra ⟶ R :=
    let B : ListAlgebra (alphabet p g) := ⟨R.a, ListsFromSyntax.nil R, ListsFromSyntax.cons R⟩
    ListsFromSyntax.hom (fold L M p g B) (by rw [ListsFromSyntax.nil_asAlgebra]; exact fold_nil _ _ _ _ _)
      (by rw [ListsFromSyntax.cons_asAlgebra]; exact fold_cons _ _ _ _ _)
  refine IsInitial.ofUniqueHom foldTo ?_
  intro R f
  apply Endofunctor.Algebra.Hom.ext
  let B : ListAlgebra (alphabet p g) := ⟨R.a, ListsFromSyntax.nil R, ListsFromSyntax.cons R⟩
  exact fold_unique L M p g B f.f (by simpa [B] using ListsFromSyntax.hom_nil f)
    (by simpa [B] using ListsFromSyntax.hom_cons f)

end CategoricalEssentialIncompleteness.V46.SlicePathLists
