module

public import CategoricalEssentialIncompleteness.V46RuleStackEvaluation
public import CategoricalEssentialIncompleteness.V46PathActionMorphisms

/-! # The action of an inference edge on an explicitly labeled suffix

At arity `i`, the input is a prefix of algebra values and a rule instance
with a value for each premise. The action keeps this prefix and appends the
value of the rule. Each input in that arity has this description.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.RuleStackPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X) {F : D} {N : ℕ} (R : RulePresentation F N)
variable (B : Endofunctor.Algebra R.inference) {U : D} (i : Fin (N+1))

def ruleEdge (r : U ⟶ R.instances i) (s : U ⟶ stack (F := F) lists) : U ⟶ ∐ (edge lists R) :=
  prod.lift r s ≫ Sigma.ι (edge lists R) i

@[simp, reassoc] theorem ruleEdge_source (r : U ⟶ R.instances i) (s : U ⟶ stack (F := F) lists) :
    ruleEdge lists R i r s ≫ source lists R = (lists F).withSuffix i s (r ≫ R.premises i) := by
  simp [ruleEdge, ← concat_premises]

@[simp, reassoc] theorem ruleEdge_target (r : U ⟶ R.instances i) (s : U ⟶ stack (F := F) lists) :
    ruleEdge lists R i r s ≫ target lists R = (lists F).concat s ((r ≫ R.conclusion i) ≫ (lists F).singleton) := by
  simp [ruleEdge]

abbrev operation := Sigma.ι (R.ruleObject B.a) i ≫ B.str.left

theorem ruleInput_source (x : U ⟶ R.ruleObject B.a i) (v : U ⟶ (lists B.a.left).algebra.carrier) :
    ruleEdge lists R i (x ≫ pullback.fst _ _) (v ≫ labels lists R B) ≫ source lists R =
      (lists B.a.left).withSuffix i v (x ≫ pullback.snd _ _) ≫ labels lists R B := by
  rw [ruleEdge_source, labels, StableListAlgebra.withSuffix_map]
  congr 1
  simp only [Category.assoc, pullback.condition]

def ruleInput (x : U ⟶ R.ruleObject B.a i) (v : U ⟶ (lists B.a.left).algebra.carrier) : U ⟶ input lists R B i :=
  pullback.lift (prod.lift (x ≫ pullback.fst _ _) (v ≫ labels lists R B))
    ((lists B.a.left).withSuffix i v (x ≫ pullback.snd _ _))
    ((Category.assoc _ _ _).symm.trans (ruleInput_source lists R B i x v))

@[simp, reassoc] theorem ruleInput_word (x : U ⟶ R.ruleObject B.a i) (v : U ⟶ (lists B.a.left).algebra.carrier) :
    ruleInput lists R B i x v ≫ inputWord lists R B i = (lists B.a.left).withSuffix i v (x ≫ pullback.snd _ _) :=
  pullback.lift_snd _ _ _

@[reassoc] theorem ruleInput_suffix (x : U ⟶ R.ruleObject B.a i) (v : U ⟶ (lists B.a.left).algebra.carrier) :
    ruleInput lists R B i x v ≫ liftSuffix lists R B i = prod.lift v (x ≫ pullback.snd _ _) := by
  let a := ruleInput lists R B i x v ≫ liftSuffix lists R B i
  have w : (lists B.a.left).withSuffix i (a ≫ prod.fst) (a ≫ prod.snd) =
      (lists B.a.left).withSuffix i v (x ≫ pullback.snd _ _) := by
    have he : prod.lift (a ≫ prod.fst) (a ≫ prod.snd) = a := by apply prod.hom_ext <;> simp
    change prod.lift (a ≫ prod.fst) (a ≫ prod.snd) ≫ (lists B.a.left).appendSuffix i = _
    rw [he]
    change (ruleInput lists R B i x v ≫ liftSuffix lists R B i) ≫ _ = _
    rw [Category.assoc, liftSuffix_word, ruleInput_word]
  have h := (lists B.a.left).withSuffix_injective i _ _ _ _ w
  exact prod.hom_ext (h.1.trans (prod.lift_fst _ _).symm) (h.2.trans (prod.lift_snd _ _).symm)

@[simp, reassoc] theorem ruleInput_arguments (x : U ⟶ R.ruleObject B.a i) (v : U ⟶ (lists B.a.left).algebra.carrier) :
    ruleInput lists R B i x v ≫ algebraArguments lists R B i = x := by
  apply pullback.hom_ext
  · simp [algebraArguments, instanceAt, ruleInput]
  · rw [Category.assoc, algebraArguments, pullback.lift_snd, ← Category.assoc, ruleInput_suffix, prod.lift_snd]

theorem edgeAction_ruleInput (x : U ⟶ R.ruleObject B.a i) (v : U ⟶ (lists B.a.left).algebra.carrier) :
    ruleInput lists R B i x v ≫ edgeAction lists R B i =
      (lists B.a.left).concat v ((x ≫ operation R B i) ≫ (lists B.a.left).singleton) := by
  simp [edgeAction, StableListAlgebra.snoc, ruleInput_suffix_assoc, ruleInput_arguments_assoc, operation]

@[simp, reassoc] theorem inputInclusion_word :
    inputInclusion lists R B i ≫ pullback.snd _ _ = inputWord lists R B i := by simp [inputInclusion, inputWord]

theorem ruleInput_action (x : U ⟶ R.ruleObject B.a i) (v : U ⟶ (lists B.a.left).algebra.carrier) :
    (action lists R B).applyEdge (ruleEdge lists R i (x ≫ pullback.fst _ _) (v ≫ labels lists R B))
      ((lists B.a.left).withSuffix i v (x ≫ pullback.snd _ _)) (ruleInput_source lists R B i x v) =
      (lists B.a.left).concat v ((x ≫ operation R B i) ≫ (lists B.a.left).singleton) := by
  let j := ruleInput lists R B i x v
  have h : pullback.lift _ _ (ruleInput_source lists R B i x v) = j ≫ inputInclusion lists R B i := by
    apply pullback.hom_ext
    · simp [j, ruleInput, ruleEdge]
    · simp [j]
  change pullback.lift _ _ _ ≫ (action lists R B).act = _
  rw [h, Category.assoc]
  have hi : inputInclusion lists R B i ≫ (action lists R B).act = edgeAction lists R B i :=
    Cofan.IsColimit.fac (inputsColimit lists R B) (edgeAction lists R B) i
  rw [hi]
  exact edgeAction_ruleInput lists R B i x v

end CategoricalEssentialIncompleteness.V46.RuleStackPaths
