module

public import CategoricalEssentialIncompleteness.V46ReindexedSyntaxRules

/-! # Transport of an inference algebra along isomorphic judgments and rule instances -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.ForwardRuleRelabelling
variable {C : Type u} [Category.{v} C] [Regular C] [FinitaryExtensive C]
variable {F G : C} {N : ℕ} {R : RulePresentation F N} {S : RulePresentation G N}
variable (χ : ForwardRuleRelabelling R S) [IsIso χ.formula] [∀ i, IsIso (χ.map i)]

def powerIsoOfIso {A B : C} (a : A ≅ B) (n : ℕ) : finitePower A n ≅ finitePower B n where
  hom := finitePowerMap a.hom n
  inv := finitePowerMap a.inv n
  hom_inv_id := by rw [← finitePowerMap_comp, a.hom_inv_id, finitePowerMap_id]
  inv_hom_id := by rw [← finitePowerMap_comp, a.inv_hom_id, finitePowerMap_id]

def relabelBranchIso (Q : Over F) (i : Fin (N+1)) :
    R.ruleObject Q i ≅ S.ruleObject ((Over.map χ.formula).obj Q) i := by
  let e := powerIsoOfIso (asIso χ.formula) i
  exact asIso (pullback.map _ _ _ _ (χ.map i) (𝟙 _) e.hom (χ.premises i).symm
    (by change finitePowerMap Q.hom i ≫ finitePowerMap χ.formula i = 𝟙 _ ≫ finitePowerMap (Q.hom ≫ χ.formula) i; simp))

omit [FinitaryExtensive C] in
theorem relabelBranch_hom (Q : Over F) (i : Fin (N+1)) : (relabelBranchIso χ Q i).hom =
    branch χ Q ((Over.map χ.formula).obj Q) (𝟙 _) (by simp) i := by
  apply pullback.hom_ext <;> simp [relabelBranchIso, branch, RulePresentation.Translation.mapRule]

omit [FinitaryExtensive C] in
@[reassoc] theorem relabelBranch_fst (Q : Over F) (i : Fin (N+1)) :
    (relabelBranchIso χ Q i).hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ χ.map i := by simp [relabelBranchIso]
omit [FinitaryExtensive C] in
@[reassoc] theorem relabelBranch_snd (Q : Over F) (i : Fin (N+1)) :
    (relabelBranchIso χ Q i).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by simp [relabelBranchIso]

def relabelInputIso (Q : Over F) : (R.inference.obj Q).left ≅ (S.inference.obj ((Over.map χ.formula).obj Q)).left :=
  Sigma.mapIso (relabelBranchIso χ Q)

theorem relabelInput_hom (Q : Over F) : (relabelInputIso χ Q).hom = ((comparison χ).app Q).left := by
  apply Sigma.hom_ext
  intro i
  change Sigma.ι _ i ≫ (Sigma.mapIso (relabelBranchIso χ Q)).hom = Sigma.ι _ i ≫ input χ _ _ _ _
  rw [Sigma.ι_mapIso_hom, input_iota, relabelBranch_hom]

def relabelComparison : R.inference ⋙ (Over.mapIso (asIso χ.formula)).functor ≅
    (Over.mapIso (asIso χ.formula)).functor ⋙ S.inference := by
  let e (Q : Over F) : ((Over.map χ.formula).obj (R.inference.obj Q)) ≅ S.inference.obj ((Over.map χ.formula).obj Q) :=
    Over.isoMk (relabelInputIso χ Q) (by rw [relabelInput_hom]; exact Over.w _)
  have he (Q : Over F) : (e Q).hom = (comparison χ).app Q := Over.OverMorphism.ext (relabelInput_hom χ Q)
  exact NatIso.ofComponents e (fun f => by rw [he, he]; exact (comparison χ).naturality f)

def relabelAlgebra (A : Endofunctor.Algebra R.inference) :=
  AlgebraTransport.mappedAlgebra (Over.mapIso (asIso χ.formula)) (relabelComparison χ) A

def relabelInitial (A : Endofunctor.Algebra R.inference) (hi : IsInitial A) : IsInitial (relabelAlgebra χ A) :=
  AlgebraTransport.initial (Over.mapIso (asIso χ.formula)) (relabelComparison χ) A hi

@[reassoc] theorem relabel_structure (A : Endofunctor.Algebra R.inference) :
    (relabelInputIso χ A.a).hom ≫ (relabelAlgebra χ A).str.left = A.str.left := by
  change (relabelInputIso χ A.a).hom ≫ (relabelInputIso χ A.a).inv ≫ A.str.left = _
  rw [Iso.hom_inv_id_assoc]

end CategoricalEssentialIncompleteness.V46.ForwardRuleRelabelling
