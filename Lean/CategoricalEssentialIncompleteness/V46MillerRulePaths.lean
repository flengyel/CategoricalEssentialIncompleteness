module

public import CategoricalEssentialIncompleteness.V46ReadingDerivationPaths
public import CategoricalEssentialIncompleteness.V46MillerDerivationWordCarrier
public import CategoricalEssentialIncompleteness.V46MillerListsStable

/-! # Paths of valid derivations at every name of a Miller parameter

The forward and inverse programs first test membership in their sources.
The forward program records a lower stack with each rule. The inverse
applies the rule to the indicated ordered suffix of trees. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.Miller.RulePaths
variable {P : Uniform.Family} {X Y : Total.TotalCategory P}

def guarded (f : X ⟶ Y) (n : ℕ) : Part ℕ :=
  (Total.supportIdentity X.obj.support n).bind (Total.val f.hom)

theorem guarded_represented (f : X ⟶ Y) : Uniform.Numerical P (guarded f) :=
  Uniform.Represented.comp (Total.val_represented (𝟙 X.obj)) (Total.val_represented f.hom)

theorem guard_value (f : X ⟶ Y) (n y : ℕ) : y ∈ guarded f n ↔ y ∈ Total.val f.hom n := by
  rw [guarded,Part.mem_bind_iff]
  constructor
  · rintro ⟨z,hz,hy⟩
    exact ((Total.mem_supportIdentity _ n z).mp hz).2 ▸ hy
  · intro hy
    exact ⟨n,(Total.mem_supportIdentity _ n n).mpr ⟨Total.val_source _ _ _ hy,rfl⟩,hy⟩

def index (f : X ⟶ Y) : ℕ := Classical.choose (guarded_represented f)

theorem index_graph (f : X ⟶ Y) {name : Bits} (hn : name ∈ P.oracles) (n y : ℕ) :
    y ∈ OracleProgram.numberedEval (index f) name n ↔ y ∈ Total.val f.hom n :=
  ((Classical.choose_spec (guarded_represented f)) name hn n y).symm.trans (guard_value f n y)

theorem domain (f : X ⟶ Y) {name : Bits} (hn : name ∈ P.oracles) (n : ℕ) :
    (OracleProgram.numberedEval (index f) name n).Dom ↔ n ∈ X.obj.support := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨y,hy⟩
    exact Total.val_source _ _ _ ((index_graph f hn n y).mp hy)
  · intro hx
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp ((Total.total_iff f.hom).mp f.property n hx)
    exact ⟨y,(index_graph f hn n y).mpr hy⟩

theorem inverse_graph (e : X ≅ Y) {p q : Bits} (hp : p ∈ P.oracles) (hq : q ∈ P.oracles) (x y : ℕ) :
    y ∈ OracleProgram.numberedEval (index e.hom) p x ↔ x ∈ OracleProgram.numberedEval (index e.inv) q y := by
  rw [index_graph _ hp,index_graph _ hq]
  constructor
  · intro hy
    have hxy : x ∈ Total.val (e.hom ≫ e.inv).hom x := by
      rw [e.hom_inv_id]
      exact (Total.mem_supportIdentity _ _ _).mpr ⟨Total.val_source _ _ _ hy,rfl⟩
    obtain ⟨y',hy',hx⟩ := (Total.mem_val_comp _ _ _ _).mp hxy
    exact Part.mem_unique hy' hy ▸ hx
  · intro hx
    have hyx : y ∈ Total.val (e.inv ≫ e.hom).hom y := by
      rw [e.inv_hom_id]
      exact (Total.mem_supportIdentity _ _ _).mpr ⟨Total.val_source _ _ _ hx,rfl⟩
    obtain ⟨x',hx',hy⟩ := (Total.mem_val_comp _ _ _ _).mp hyx
    exact Part.mem_unique hx' hx ▸ hy

open Derivation
variable {J : Total.TotalCategory P} {N : ℕ} (R : RulePresentation J N)

abbrev lists (V : Total.TotalCategory P) : StableListAlgebra V := Lists.stable V.obj

def algebraIso : wordAlgebra R ≅ RuleStackPaths.algebra lists R :=
  RuleTreePaths.iso lists R (wordAlgebra R) (wordInitial R)

def codeIso : successfulWordObject R ≅ (RuleStackPaths.derivations lists R).left :=
  (Over.forget _).mapIso ((Endofunctor.Algebra.forget _).mapIso (algebraIso R))

abbrev recordIndex := index (codeIso R).hom
abbrev readIndex := index (codeIso R).inv

theorem record_domain {name : Bits} (hn : name ∈ P.oracles) (d : ℕ) :
    (OracleProgram.numberedEval (recordIndex R) name d).Dom ↔
      ∃ formula output, output ∈ Total.val (validatorFold R).f.hom d ∧
        output ∈ Total.val (coprod.inr : J ⟶ OptionSyntax.obj J).hom formula :=
  (domain (codeIso R).hom hn d).trans (successfulWord_validated R d)

theorem read_domain {name : Bits} (hn : name ∈ P.oracles) (path : ℕ) :
    (OracleProgram.numberedEval (readIndex R) name path).Dom ↔
      path ∈ (RuleStackPaths.derivations lists R).left.obj.support := domain (codeIso R).inv hn path

theorem inverse_programs {p q : Bits} (hp : p ∈ P.oracles) (hq : q ∈ P.oracles) (tree path : ℕ) :
    path ∈ OracleProgram.numberedEval (recordIndex R) p tree ↔ tree ∈ OracleProgram.numberedEval (readIndex R) q path :=
  inverse_graph (codeIso R) hp hq tree path

theorem conclusion_square : (codeIso R).hom ≫ (RuleStackPaths.derivations lists R).hom = wordConclusion R :=
  Over.w (algebraIso R).hom.f

theorem record_lower {U : Total.TotalCategory P} (i : Fin (N+1)) (x : U ⟶ R.ruleObject (wordAlgebra R).a i)
    (s : U ⟶ RuleStackPaths.stack (F := J) lists) :
    ∃ h, RuleTreePaths.recordAt lists R (wordAlgebra R) (wordInitial R) s (x ≫ wordConstructor R i) =
      InternalGraphPaths.compose _ _ _ _ (RuleTreePaths.childPath lists R (wordAlgebra R) (wordInitial R) i x s)
        (RuleStackPaths.ruleEdge lists R i (x ≫ pullback.fst _ _) s ≫ InternalGraphPaths.edgePath _ _ _ _) h :=
  RuleTreePaths.recordAt_node lists R (wordAlgebra R) (wordInitial R) i x s

end CategoricalEssentialIncompleteness.V46.Miller.RulePaths
