/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46DerivationTreeMatching
public import CategoricalEssentialIncompleteness.V46FiniteInferenceEvaluation
public import CategoricalEssentialIncompleteness.V46NumericalDerivationPresentation
public import CategoricalEssentialIncompleteness.V46NumericalArithmeticGraphsFunctor

/-! # Paired derivation codes of a numerical rule presentation

A rule label is stored as the numerical code of its tuple. The arithmetic
presentation over true arithmetic checks the immediate premise conclusions
in order. The equivalence with numerical tuples gives a one-dimensional
object with this predicate as its carrier.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoricalEssentialIncompleteness.V46.SyntacticPredicates
namespace CategoricalEssentialIncompleteness.V46.NumericalDerivation.PairedCodes
open SyntacticDerivation
local notation "E" => NumericalNamed.literalEquivalence
variable {F : NumericalTuples.Object} {N : ℕ} (R : RulePresentation F N)

abbrev rules := FiniteRuleTransport.mappedRules (E).inverse R

abbrev predicate : Carrier := RecursiveCodes.carrier 𝗧𝗔 (rules R)

def object : NumericalTuples.Object := NumericalCoordinates.predicateObject (predicate R)

theorem dimension : (object R).dimension = 1 := rfl

theorem label_code (i : Fin (N+1)) (a : ℕ) :
    ((rules R).instances i).val.Evalb ![a] ↔
      ∃ t : NumericalTuples.Tuple (R.instances i).dimension, t ∈ (R.instances i).support ∧
        NumericalTuples.code (R.instances i).dimension t = a :=
  NumericalCoordinates.codedPredicate_eval (R.instances i) a

theorem node_domain (i : Fin (N+1)) (a : ℕ) (d : Fin i.val → ℕ) :
    RecursiveCodes.node i.val a d ∈ (object R).support ↔
      ∃ r : SyntacticLists.Obj 𝗧𝗔 ℕ ((rules R).instances i), r.val = a ∧
      ∃ p : Fin i.val → SyntacticLists.Obj 𝗧𝗔 ℕ (predicate R), (∀ k, (p k).val = d k) ∧
        ∀ k, (SyntacticLists.F 𝗧𝗔 ℕ).map
          ((rules R).premises i ≫ StandardInduction.finiteChild 𝗧𝗔 _ i.val k) r =
          (SyntacticLists.F 𝗧𝗔 ℕ).map (RecursiveCodes.conclusion 𝗧𝗔 (rules R)) (p k) :=
  RecursiveCodes.node_domain 𝗧𝗔 (rules R) ℕ i a d

abbrev mapped := FiniteInferenceEvaluation.algebra (E).inverse R (codeAlgebra R)

def mappedInitial : IsInitial (mapped R) :=
  AlgebraTransport.initial (Over.post (X := F) (E).inverse).asEquivalence
    (FiniteInferenceEvaluation.comparison (E).inverse R) (codeAlgebra R) (codeInitial R)

def algebraIso : mapped R ≅ RecursiveCodes.treeAlgebra 𝗧𝗔 (rules R) :=
  (mappedInitial R).uniqueUpToIso (RecursiveCodes.treeInitial 𝗧𝗔 (rules R))

def predicateIso : (E).inverse.obj (codeObject R) ≅ predicate R :=
  (Over.forget _).mapIso ((Endofunctor.Algebra.forget _).mapIso (algebraIso R))

theorem predicateIso_conclusion : (predicateIso R).hom ≫ RecursiveCodes.conclusion 𝗧𝗔 (rules R) =
    (E).inverse.map (codeConclusion R) := Over.w (algebraIso R).hom.f

def iso : codeObject R ≅ object R :=
  ((E).counitIso.app _).symm ≪≫ (E).functor.mapIso (predicateIso R) ≪≫
    NumericalCoordinates.predicatePresentationIso (predicate R)

def conclusion : object R ⟶ F :=
  (NumericalCoordinates.predicatePresentationIso (predicate R)).inv ≫
    (E).functor.map (RecursiveCodes.conclusion 𝗧𝗔 (rules R)) ≫ (E).counitIso.hom.app F

@[reassoc] theorem iso_conclusion : (iso R).hom ≫ conclusion R = codeConclusion R := by
  simp only [iso,conclusion,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc,
    Iso.hom_inv_id_assoc,← Functor.map_comp_assoc,predicateIso_conclusion]
  exact ((E).counitIso.inv.naturality_assoc (codeConclusion R) ((E).counitIso.hom.app F)).symm.trans
    (by simp)

end CategoricalEssentialIncompleteness.V46.NumericalDerivation.PairedCodes
