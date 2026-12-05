module
public import CategoricalEssentialIncompleteness.V46RuleStackInitiality

/-! # Recording ordered derivations as paths above a lower stack

For an inference algebra with a chosen initial structure, fold its ordered
constructors into the path algebra of Appendix A.1. At a root the last edge
retains the original rule label and the stack present before its children. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.RuleTreePaths
open InternalGraphPaths RuleStackPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X) {F : D} {N : ℕ} (R : RulePresentation F N)
variable (B : Endofunctor.Algebra R.inference) (I : IsInitial B) {U : D}

def record : B ⟶ algebra lists R := I.to (algebra lists R)

def readPath : algebra lists R ⟶ B := evaluationHom lists R B

theorem record_read : (record lists R B I).f.left ≫ (readPath lists R B).f.left = 𝟙 B.a.left :=
  congrArg (fun f : B ⟶ B => f.f.left) (I.hom_ext (record lists R B I ≫ readPath lists R B) (𝟙 B))

theorem read_record : (readPath lists R B).f.left ≫ (record lists R B I).f.left = 𝟙 (derivations lists R).left :=
  (evalProof_map lists R (record lists R B I)).trans (evalProof_self lists R)

def iso : B ≅ algebra lists R where
  hom := record lists R B I
  inv := readPath lists R B
  hom_inv_id := I.hom_ext _ _
  inv_hom_id := by
    apply Endofunctor.Algebra.Hom.ext
    apply Over.OverMorphism.ext
    exact read_record lists R B I

def recordAt (s : U ⟶ stack (F := F) lists) (d : U ⟶ B.a.left) : U ⟶ path lists R :=
  prefixPath lists R s ((d ≫ (record lists R B I).f.left) ≫ proofPath lists R)

@[simp] theorem recordAt_source (s : U ⟶ stack (F := F) lists) (d : U ⟶ B.a.left) :
    recordAt lists R B I s d ≫ pathSource lists R = s := by
  rw [recordAt,prefixPath_source,Category.assoc,proofPath_source]
  exact (congrArg ((lists F).concat s) ((lists F).comp_emptyWord (d ≫ (record lists R B I).f.left))).trans ((lists F).concat_empty _)

@[simp] theorem recordAt_target (s : U ⟶ stack (F := F) lists) (d : U ⟶ B.a.left) :
    recordAt lists R B I s d ≫ pathTarget lists R = (lists F).concat s ((d ≫ B.a.hom) ≫ (lists F).singleton) := by
  simp only [recordAt,prefixPath_target,Category.assoc,proofPath_target]
  change (lists F).concat s (d ≫ (record lists R B I).f.left ≫ (algebra lists R).a.hom ≫ _) = _
  rw [Over.w_assoc]

def recordedChildren (i : Fin (N+1)) (x : U ⟶ R.ruleObject B.a i) :
    U ⟶ finitePower (derivations lists R).left i :=
  (x ≫ pullback.snd _ _) ≫ finitePowerMap (record lists R B I).f.left i

def childPath (i : Fin (N+1)) (x : U ⟶ R.ruleObject B.a i) (s : U ⟶ stack (F := F) lists) :
    U ⟶ path lists R := prefixPath lists R s
      (premisePaths lists R i (recordedChildren lists R B I i x) ≫ underlyingPath lists R)

/-- Concatenate the children's paths in order, then append the one edge
with the original label and the lower stack. -/
theorem recordAt_node (i : Fin (N+1)) (x : U ⟶ R.ruleObject B.a i) (s : U ⟶ stack (F := F) lists) :
    ∃ h, recordAt lists R B I s (x ≫ operation R B i) =
      compose _ _ _ _ (childPath lists R B I i x s)
        (ruleEdge lists R i (x ≫ pullback.fst _ _) s ≫ edgePath _ _ _ _) h := by
  let z : U ⟶ R.ruleObject (derivations lists R) i := x ≫ R.ruleMap (record lists R B I).f i
  let p := premisePaths lists R i (recordedChildren lists R B I i x) ≫ underlyingPath lists R
  let e := ruleEdge lists R i (x ≫ pullback.fst _ _) ((lists F).emptyWord U) ≫
    edgePath (lists (∐ (edge lists R))) (lists (stack (F := F) lists)) (source lists R) (target lists R)
  have hc : z ≫ premiseTuple lists R i = recordedChildren lists R B I i x := by
    exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (R.ruleMap_snd (record lists R B I).f i)).trans (Category.assoc _ _ _).symm)
  have hr : z ≫ pullback.fst (R.premises i) (finitePowerMap (derivations lists R).hom i) = x ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (R.ruleMap_fst (record lists R B I).f i))
  obtain ⟨hv,he⟩ := rulePath_decomposes lists R i z
  have ha : (x ≫ operation R B i) ≫ (record lists R B I).f.left = z ≫ rulePath lists R i := by
    rw [Category.assoc,operation_hom R (record lists R B I),operation_algebra]
    exact (Category.assoc _ _ _).symm
  have hp : p ≫ pathTarget lists R = e ≫ pathSource lists R := by simpa only [p,e,hc,hr] using hv
  have hrp : ((x ≫ operation R B i) ≫ (record lists R B I).f.left) ≫ proofPath lists R =
      compose _ _ _ _ p e hp := by
    rw [ha]
    exact he.trans (compose_congr _ _ (by rw [hc]) (by rw [hr]))
  have hlast : prefixPath lists R s e =
      ruleEdge lists R i (x ≫ pullback.fst _ _) s ≫ edgePath _ _ _ _ := by
    dsimp only [e]
    rw [prefixPath_ruleEdge,StableListAlgebra.concat_empty]
  have hadj : (prefixPath lists R s p) ≫ pathTarget lists R = (prefixPath lists R s e) ≫ pathSource lists R := by simp [hp]
  refine ⟨hadj.trans (congrArg (· ≫ pathSource lists R) hlast),?_⟩
  change prefixPath lists R s _ = _
  rw [hrp,prefixPath_compose]
  exact compose_congr _ _ rfl hlast

end CategoricalEssentialIncompleteness.V46.RuleTreePaths
