module

public import CategoricalEssentialIncompleteness.V46RuleStackPrefix
public import CategoricalEssentialIncompleteness.V46ListFiniteSuffixes

/-! # The action of an inference rule on lists of algebra values

The right-constructor pullback lifts the whole ordered suffix of an input
stack. An algebra for the inference rules supplies the replacement entry.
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
variable {U : D}

theorem concat_premises (n : ℕ) (v : U ⟶ stack (F := F) lists) (x : U ⟶ finitePower F n) :
    (lists F).concat v (x ≫ premisesWord lists F n) = (lists F).withSuffix n v x := by
  induction n with
  | zero =>
    rw [StableListAlgebra.withSuffix_zero]
    change (lists F).concat v (x ≫ (lists F).algebra.nil) = v
    rw [terminalIsTerminal.hom_ext x (terminal.from U)]
    exact (lists F).concat_empty v
  | succ n ih =>
    cases n with
    | zero =>
      change U ⟶ F at x
      change (lists F).concat v (x ≫ (lists F).singleton) = prod.lift v x ≫ (lists F).snoc
      rw [StableListAlgebra.snoc, StableListAlgebra.comp_concat, prod.lift_fst, prod.lift_snd_assoc]
    | succ n =>
      rw [StableListAlgebra.withSuffix_succ]
      change (lists F).concat v (x ≫ (lists F).concat (prod.fst ≫ premisesWord lists F (n+1))
        (prod.snd ≫ (lists F).singleton)) = _
      rw [StableListAlgebra.comp_concat, ← StableListAlgebra.concat_assoc, ← Category.assoc, ih]
      simp [StableListAlgebra.snoc]

variable (B : Endofunctor.Algebra R.inference)
abbrev input (i : Fin (N+1)) := pullback (Sigma.ι (edge lists R) i ≫ source lists R)
  ((lists B.a.left).mapEntries (lists F) B.a.hom)

def instanceAt (i : Fin (N+1)) : input lists R B i ⟶ R.instances i :=
  pullback.fst _ _ ≫ prod.fst
def stackAt (i : Fin (N+1)) : input lists R B i ⟶ stack (F := F) lists :=
  pullback.fst _ _ ≫ prod.snd
def inputWord (i : Fin (N+1)) : input lists R B i ⟶ (lists B.a.left).algebra.carrier :=
  pullback.snd _ _

/-- Lift the prefix and its finite suffix to lists and tuples of algebra values. -/
def liftSuffix (i : Fin (N+1)) : input lists R B i ⟶ (lists B.a.left).algebra.carrier ⨯ finitePower B.a.left i :=
  ((lists B.a.left).mapEntries_suffix_pullback (lists F) B.a.hom i).lift (inputWord lists R B i)
    (prod.lift (stackAt lists R B i) (instanceAt lists R B i ≫ R.premises i)) (by
      change pullback.snd _ _ ≫ _ = (lists F).withSuffix i _ _
      let k : input lists R B i ⟶ edge lists R i := pullback.fst _ _
      calc
        _ = k ≫ (Sigma.ι (edge lists R) i ≫ source lists R) := pullback.condition.symm
        _ = k ≫ (lists F).concat prod.snd (prod.fst ≫ R.premises i ≫ premisesWord lists F i) :=
          congrArg (k ≫ ·) (source_injection lists R i)
        _ = _ := by rw [← concat_premises]; simp [k, stackAt, instanceAt])

@[simp, reassoc] theorem liftSuffix_word (i : Fin (N+1)) :
    liftSuffix lists R B i ≫ (lists B.a.left).appendSuffix i = inputWord lists R B i :=
  IsPullback.lift_fst _ _ _ _

theorem liftSuffix_values (i : Fin (N+1)) :
    liftSuffix lists R B i ≫ prod.map ((lists B.a.left).mapEntries (lists F) B.a.hom)
      (finitePowerMap B.a.hom i) =
      prod.lift (stackAt lists R B i) (instanceAt lists R B i ≫ R.premises i) :=
  IsPullback.lift_snd _ _ _ _

@[reassoc] theorem liftSuffix_prefix (i : Fin (N+1)) :
    liftSuffix lists R B i ≫ prod.fst ≫ (lists B.a.left).mapEntries (lists F) B.a.hom = stackAt lists R B i := by
  simpa using congrArg (· ≫ prod.fst) (liftSuffix_values lists R B i)

@[reassoc] theorem liftSuffix_premises (i : Fin (N+1)) :
    liftSuffix lists R B i ≫ prod.snd ≫ finitePowerMap B.a.hom i = instanceAt lists R B i ≫ R.premises i := by
  simpa using congrArg (· ≫ prod.snd) (liftSuffix_values lists R B i)

def algebraArguments (i : Fin (N+1)) : input lists R B i ⟶ R.ruleObject B.a i :=
  pullback.lift (instanceAt lists R B i) (liftSuffix lists R B i ≫ prod.snd)
    (by rw [Category.assoc, liftSuffix_premises])

/-- Replace the lifted suffix by the result of the corresponding algebra operation. -/
def edgeAction (i : Fin (N+1)) : input lists R B i ⟶ (lists B.a.left).algebra.carrier :=
  prod.lift (liftSuffix lists R B i ≫ prod.fst) (algebraArguments lists R B i ≫ Sigma.ι _ i ≫ B.str.left) ≫
    (lists B.a.left).snoc

theorem edgeAction_target (i : Fin (N+1)) :
    edgeAction lists R B i ≫ (lists B.a.left).mapEntries (lists F) B.a.hom =
    pullback.fst _ _ ≫ Sigma.ι (edge lists R) i ≫ target lists R := by
  have hb : Sigma.ι _ i ≫ B.str.left ≫ B.a.hom = R.ruleConclusion B.a i := by
    rw [Over.w B.str]
    exact Sigma.ι_comp_desc _ _
  simp only [edgeAction, Category.assoc, StableListAlgebra.snoc_mapEntries, prod.lift_map_assoc,
    liftSuffix_prefix, hb, target_injection, StableListAlgebra.comp_concat]
  simp [StableListAlgebra.snoc, algebraArguments, RulePresentation.ruleConclusion, stackAt, instanceAt]

end CategoricalEssentialIncompleteness.V46.RuleStackPaths
