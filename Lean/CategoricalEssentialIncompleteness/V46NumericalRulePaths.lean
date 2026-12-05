module

public import CategoricalEssentialIncompleteness.V46ReadingDerivationPaths
public import CategoricalEssentialIncompleteness.V46NumericalPairedNodeValues
public import CategoricalEssentialIncompleteness.V46NumericalStableLists

/-! # Numerical paired derivations and paths of decoded rules

The tree stores each rule by a code at the dimension of its label object.
The edge stores the tuple itself and the lower judgment stack. Reading the
edge applies the paired constructor to the ordered suffix of trees. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.NumericalDerivation.PairedCodes.Paths
open SyntacticDerivation SyntacticLists
variable {J : NumericalTuples.Object} {N : ℕ} (R : RulePresentation J N)
local notation "L" => NumericalStableLists.stableListAlgebra

def overIso : Over.mk (conclusion R) ≅ (codeAlgebra R).a :=
  (Over.isoMk (iso R) (iso_conclusion R)).symm

def pairedAlgebra : Endofunctor.Algebra R.inference where
  a := Over.mk (conclusion R)
  str := R.inference.map (overIso R).hom ≫ (codeAlgebra R).str ≫ (overIso R).inv

def pairedIso : pairedAlgebra R ≅ codeAlgebra R :=
  Endofunctor.Algebra.isoMk (overIso R) (by simp [pairedAlgebra])

def pairedInitial : IsInitial (pairedAlgebra R) := (codeInitial R).ofIso (pairedIso R).symm

def algebraIso : pairedAlgebra R ≅ RuleStackPaths.algebra (L) R :=
  RuleTreePaths.iso (L) R (pairedAlgebra R) (pairedInitial R)

def codeIso : object R ≅ (RuleStackPaths.derivations (L) R).left :=
  (Over.forget _).mapIso ((Endofunctor.Algebra.forget _).mapIso (algebraIso R))

theorem conclusion_square : (codeIso R).hom ≫ (RuleStackPaths.derivations (L) R).hom = conclusion R :=
  Over.w (algebraIso R).hom.f

abbrev recordProgram := (codeIso R).hom.restrictedProgram
abbrev readProgram := (codeIso R).inv.restrictedProgram

theorem record_partrec : Partrec (recordProgram R) := (codeIso R).hom.restrictedProgram_partrec
theorem read_partrec : Partrec (readProgram R) := (codeIso R).inv.restrictedProgram_partrec

theorem record_domain (d : ℕ) : (recordProgram R d).Dom ↔ d ∈ (object R).support :=
  ((codeIso R).hom.restrictedProgram_domain d).trans (by
    change (∃ a : ℕ, a ∈ (object R).support ∧ a = d) ↔ _
    simp)

theorem read_domain (p : ℕ) : (readProgram R p).Dom ↔
    p ∈ NumericalTuples.codedSupport (RuleStackPaths.derivations (L) R).left :=
  (codeIso R).inv.restrictedProgram_domain p

theorem inverse_programs (d p : ℕ) : p ∈ recordProgram R d ↔ d ∈ readProgram R p := by
  rw [NumericalTuples.Map.restrictedProgram_graph, NumericalTuples.Map.restrictedProgram_graph]
  constructor
  · rintro ⟨x,rfl,rfl⟩
    refine ⟨(codeIso R).hom.toFun x,rfl,?_⟩
    exact congrArg (fun y => NumericalTuples.code (object R).dimension y.val)
      (congrArg (fun f => NumericalTuples.Map.toFun f x) (codeIso R).hom_inv_id)
  · rintro ⟨y,rfl,rfl⟩
    refine ⟨(codeIso R).inv.toFun y,rfl,?_⟩
    exact congrArg (fun x => NumericalTuples.code (RuleStackPaths.derivations (L) R).left.dimension x.val)
      (congrArg (fun f => NumericalTuples.Map.toFun f y) (codeIso R).inv_hom_id)

/-- Each numerical input carries a tuple at the dimension of the original
rule. Its value in the node is the code of that tuple. -/
theorem paired_node (i : Fin (N+1)) (u : NumericalTuples.Point (R.ruleObject (codeAlgebra R).a i)) :
    ((RuleStackPaths.operation R (pairedAlgebra R) i).toFun ((R.ruleMap (pairedIso R).inv.f i).toFun u)).val =
      RecursiveCodes.node i.val (NumericalTuples.code (R.instances i).dimension
        ((pullback.fst (R.premises i) (finitePowerMap (codeAlgebra R).a.hom i.val)).toFun u).val)
        (fun k => ((F 𝗧𝗔 ℕ).map (RecursiveCodes.inputChild 𝗧𝗔 (rules R) _ i k)
            ((inputCoordinates R i).hom.toFun u)).val) := by
  have he := congrArg (fun f => (f.toFun u).val) (RuleStackPaths.operation_hom R (pairedIso R).inv i)
  exact he.symm.trans ((constructor_value R i u).trans (by rw [input_label_value]))

/-- The matched rule tuple is recovered by the inverse coordinate at its
own dimension, before computing the premise and conclusion on the edge. -/
theorem decoded_rule (i : Fin (N+1)) (u : NumericalTuples.Point (R.ruleObject (codeAlgebra R).a i)) :
    NumericalTuples.decodeTuple (R.instances i).dimension
      ((F 𝗧𝗔 ℕ).map (RecursiveCodes.inputRuleLabel 𝗧𝗔 (rules R) _ i)
        ((inputCoordinates R i).hom.toFun u)).val =
      Part.some ((pullback.fst (R.premises i) (finitePowerMap (codeAlgebra R).a.hom i.val)).toFun u).val := by
  rw [input_label_value, NumericalTuples.decodeTuple_code]

theorem record_lower {U : NumericalTuples.Object} (i : Fin (N+1)) (x : U ⟶ R.ruleObject (pairedAlgebra R).a i)
    (s : U ⟶ RuleStackPaths.stack (F := J) (L)) :
    ∃ h, RuleTreePaths.recordAt (L) R (pairedAlgebra R) (pairedInitial R) s (x ≫ RuleStackPaths.operation R (pairedAlgebra R) i) =
      InternalGraphPaths.compose _ _ _ _ (RuleTreePaths.childPath (L) R (pairedAlgebra R) (pairedInitial R) i x s)
        (RuleStackPaths.ruleEdge (L) R i (x ≫ pullback.fst _ _) s ≫ InternalGraphPaths.edgePath _ _ _ _) h :=
  RuleTreePaths.recordAt_node (L) R (pairedAlgebra R) (pairedInitial R) i x s

end CategoricalEssentialIncompleteness.V46.NumericalDerivation.PairedCodes.Paths
