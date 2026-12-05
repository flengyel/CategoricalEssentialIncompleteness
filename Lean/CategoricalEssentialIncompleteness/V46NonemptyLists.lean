module

public import CategoricalEssentialIncompleteness.V46ListConstructorPullbacks
public import CategoricalEssentialIncompleteness.V46PathDecomposition

/-! # The prefix and last entry of a nonempty internal list -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.StableListAlgebra
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {A U : D} (L : StableListAlgebra A)

def snocCasesOver (w : U ⟶ L.algebra.carrier) :
    IsColimit (BinaryCofan.mk (pullback.fst w L.algebra.nil) (pullback.fst w L.snoc)) :=
  ((BinaryCofan.isVanKampen_iff _).mp (FinitaryExtensive.vanKampen _ L.snocColimit)
    (BinaryCofan.mk (pullback.fst w L.algebra.nil) (pullback.fst w L.snoc))
    (pullback.snd _ _) (pullback.snd _ _) w pullback.condition.symm pullback.condition.symm).mpr
      ⟨IsPullback.of_hasPullback _ _, IsPullback.of_hasPullback _ _⟩ |>.some

/-- Split a head and tail into the longest proper prefix and the last entry. -/
def splitLast (e : U ⟶ A) (w : U ⟶ L.algebra.carrier) : U ⟶ L.algebra.carrier ⨯ A :=
  BinaryCofan.IsColimit.desc (L.snocCasesOver w)
    (prod.lift (L.emptyWord _) (pullback.fst w L.algebra.nil ≫ e))
    (prod.lift (L.consEntry (pullback.fst w L.snoc ≫ e) (pullback.snd w L.snoc ≫ prod.fst))
      (pullback.snd w L.snoc ≫ prod.snd))

theorem pair_snoc (v : U ⟶ L.algebra.carrier) (a : U ⟶ A) :
    prod.lift v a ≫ L.snoc = L.concat v (a ≫ L.singleton) := by
  simp [snoc]

@[reassoc] theorem splitLast_snoc (e : U ⟶ A) (w : U ⟶ L.algebra.carrier) :
    L.splitLast e w ≫ L.snoc = L.consEntry e w := by
  apply BinaryCofan.IsColimit.hom_ext (L.snocCasesOver w)
  · let k := pullback.fst w L.algebra.nil
    have hw : k ≫ w = L.emptyWord _ := pullback.condition.trans (congrArg (· ≫ L.algebra.nil) (terminalIsTerminal.hom_ext _ _))
    change k ≫ L.splitLast e w ≫ L.snoc = k ≫ _
    have h₀ : k ≫ L.splitLast e w = prod.lift (L.emptyWord _) (k ≫ e) := BinaryCofan.IsColimit.inl_desc (L.snocCasesOver w) _ _
    rw [← Category.assoc, h₀, pair_snoc, empty_concat, L.comp_consEntry, hw]
    simp [consEntry, emptyWord, singleton, prod.comp_lift_assoc]
  · let k := pullback.fst w L.snoc
    let j := pullback.snd w L.snoc
    have hw : k ≫ w = L.concat (j ≫ prod.fst) ((j ≫ prod.snd) ≫ L.singleton) := by
      refine pullback.condition.trans ?_
      change j ≫ L.concat prod.fst (prod.snd ≫ L.singleton) = _
      rw [L.comp_concat, Category.assoc]
    change k ≫ L.splitLast e w ≫ L.snoc = k ≫ _
    have h₁ : k ≫ L.splitLast e w = prod.lift (L.consEntry (k ≫ e) (j ≫ prod.fst)) (j ≫ prod.snd) :=
      BinaryCofan.IsColimit.inr_desc (L.snocCasesOver w) _ _
    rw [← Category.assoc, h₁, pair_snoc, cons_concat, L.comp_consEntry, hw]

theorem snoc_injective {a b : U ⟶ L.algebra.carrier ⨯ A} (h : a ≫ L.snoc = b ≫ L.snoc) : a = b := by
  have : Mono L.snoc := FinitaryExtensive.mono_inr_of_isColimit L.snocColimit
  exact (cancel_mono _).mp h

end CategoricalEssentialIncompleteness.V46.StableListAlgebra
