module

public import CategoricalEssentialIncompleteness.V46RuleStackAlgebra
public import CategoricalEssentialIncompleteness.V46RuleStackEdgeAction
public import CategoricalEssentialIncompleteness.V46PathActionLaws

/-! # Evaluating a derivation path on the empty list of algebra values

The actions indexed by the finitely many rule arities assemble by stability
of the coproduct. Acting on the empty word along a derivation yields a single
algebra value over its conclusion.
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
variable (B : Endofunctor.Algebra R.inference)

abbrev labels := (lists B.a.left).mapEntries (lists F) B.a.hom
abbrev inputs := pullback (source lists R) (labels lists R B)

def inclusion (i : Fin (N+1)) : Over.mk (Sigma.ι (edge lists R) i ≫ source lists R) ⟶ Over.mk (source lists R) :=
  Over.homMk (Sigma.ι (edge lists R) i) rfl

def inputInclusion (i : Fin (N+1)) : input lists R B i ⟶ inputs lists R B :=
  ((Over.pullback (labels lists R B)).map (inclusion lists R i)).left

@[simp, reassoc] theorem inputInclusion_fst (i : Fin (N+1)) :
    inputInclusion lists R B i ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Sigma.ι (edge lists R) i := by
  simp [inputInclusion, inclusion]

def inputsColimit : IsColimit (Cofan.mk (inputs lists R B) (inputInclusion lists R B)) := by
  let α : Discrete.functor (input lists R B) ⟶ Discrete.functor (edge lists R) :=
    Discrete.natTrans fun i => pullback.fst _ _
  apply Nonempty.some
  apply FinitaryPreExtensive.isUniversal_finiteCoproducts (coproductIsCoproduct (edge lists R)) _
    α (pullback.fst _ _)
  · ext i
    exact (inputInclusion_fst lists R B i.as).symm
  · intro i j f
    exact IsPullback.of_horiz_isIso (CommSq.mk (α.naturality f))
  · intro i
    apply IsPullback.of_right _ (inputInclusion_fst lists R B i.as)
      (IsPullback.of_hasPullback (source lists R) (labels lists R B)).flip
    simpa [inputInclusion, inclusion] using (IsPullback.of_hasPullback
      (Sigma.ι (edge lists R) i.as ≫ source lists R) (labels lists R B)).flip

/-- Each labeled stack over the source of a rule edge is acted on by the operation of that arity. -/
def action : InternalGraphPaths.Action (source lists R) (target lists R) (labels lists R B) where
  act := Cofan.IsColimit.desc (inputsColimit lists R B) (edgeAction lists R B)
  over := by
    apply Cofan.IsColimit.hom_ext (inputsColimit lists R B)
    intro i
    change inputInclusion lists R B i ≫ Cofan.IsColimit.desc (inputsColimit lists R B) (edgeAction lists R B) ≫ _ = _
    have hi : inputInclusion lists R B i ≫ Cofan.IsColimit.desc (inputsColimit lists R B) (edgeAction lists R B) = edgeAction lists R B i :=
      Cofan.IsColimit.fac (inputsColimit lists R B) (edgeAction lists R B) i
    rw [← Category.assoc, hi]
    change edgeAction lists R B i ≫ (lists B.a.left).mapEntries (lists F) B.a.hom = _
    rw [edgeAction_target]
    exact (inputInclusion_fst_assoc lists R B i (target lists R)).symm

def runProof :
    (derivations lists R).left ⟶ InternalGraphPaths.Action.Run (lists (∐ (edge lists R)))
      (lists (stack (F := F) lists)) (s := source lists R) (t := target lists R) (labels lists R B) :=
  InternalGraphPaths.Action.makeRun _ _ (proofPath lists R) ((lists B.a.left).emptyWord _) (by
    rw [proofPath_source]
    exact ((lists B.a.left).empty_mapEntries (lists F) B.a.hom).symm)

def resultWord : (derivations lists R).left ⟶ (lists B.a.left).algebra.carrier :=
  runProof lists R B ≫ InternalGraphPaths.Action.actPath _ _ (action lists R B)

@[reassoc] theorem resultWord_labels :
    resultWord lists R B ≫ labels lists R B = (derivations lists R).hom ≫ (lists F).singleton := by
  rw [resultWord, Category.assoc, InternalGraphPaths.Action.actPath_over, runProof,
    InternalGraphPaths.Action.make_remaining_assoc, proofPath_target]

/-- Split the result word immediately before its last entry. -/
def resultPair : (derivations lists R).left ⟶ (lists B.a.left).algebra.carrier ⨯ B.a.left := by
  let L := lists B.a.left
  let M := lists F
  let c := (derivations lists R).hom
  let h : resultWord lists R B ≫ L.mapEntries M B.a.hom =
      prod.lift (M.emptyWord _) c ≫ M.snoc := by
    rw [StableListAlgebra.snoc, StableListAlgebra.comp_concat, prod.lift_fst, prod.lift_snd_assoc,
      StableListAlgebra.empty_concat]
    exact resultWord_labels lists R B
  exact (L.mapEntries_snoc_pullbacks M B.a.hom).2.lift (resultWord lists R B)
    (prod.lift (M.emptyWord _) c) h

@[reassoc] theorem resultPair_snoc : resultPair lists R B ≫ (lists B.a.left).snoc = resultWord lists R B :=
  IsPullback.lift_fst _ _ _ _

theorem resultPair_labels : resultPair lists R B ≫ prod.map (labels lists R B) B.a.hom =
    prod.lift ((lists F).emptyWord _) (derivations lists R).hom := IsPullback.lift_snd _ _ _ _

/-- The evaluation morphism on proofs is the unique entry of the resulting singleton. -/
def evalProof : (derivations lists R).left ⟶ B.a.left := resultPair lists R B ≫ prod.snd

@[simp, reassoc] theorem evalProof_conclusion : evalProof lists R B ≫ B.a.hom = (derivations lists R).hom := by
  simpa [evalProof] using congrArg (· ≫ prod.snd) (resultPair_labels lists R B)

theorem resultPair_prefix : resultPair lists R B ≫ prod.fst = (lists B.a.left).emptyWord _ := by
  let L := lists B.a.left
  let M := lists F
  let v := resultPair lists R B ≫ prod.fst
  have h : v ≫ L.mapEntries M B.a.hom = M.emptyWord _ := by
    simpa [v, labels] using congrArg (· ≫ prod.fst) (resultPair_labels lists R B)
  let pb := (L.mapEntries_snoc_pullbacks M B.a.hom).1
  let k := pb.lift v (terminal.from _) h
  have hk : k ≫ L.algebra.nil = v := pb.lift_fst _ _ _
  have he : k = terminal.from _ := terminalIsTerminal.hom_ext _ _
  exact hk.symm.trans (congrArg (· ≫ L.algebra.nil) he)

theorem resultWord_singleton : resultWord lists R B = evalProof lists R B ≫ (lists B.a.left).singleton := by
  rw [← resultPair_snoc, StableListAlgebra.snoc, StableListAlgebra.comp_concat, resultPair_prefix,
    StableListAlgebra.empty_concat, evalProof, Category.assoc]

/-- The resulting generalized algebra value lies over the conclusion of the proof. -/
def evaluation : derivations lists R ⟶ B.a :=
  Over.homMk (evalProof lists R B) (evalProof_conclusion lists R B)

end CategoricalEssentialIncompleteness.V46.RuleStackPaths
