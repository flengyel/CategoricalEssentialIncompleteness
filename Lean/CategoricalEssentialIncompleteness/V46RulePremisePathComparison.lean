module

public import CategoricalEssentialIncompleteness.V46RulePrefixFunctorComparison

/-! # Reindexing the ordered paths of the premises of a rule -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v v' u u'
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46.RuleStackBaseChange
open RuleStackPaths FiniteRuleTransport
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
variable [Regular C] [FinitaryExtensive C] [Regular D] [FinitaryExtensive D]
variable {K : C ⥤ D} [PreservesFiniteLimits K] [PreservesFiniteCoproducts K]
variable {L : (X : C) → StableListAlgebra X} {M : (Y : D) → StableListAlgebra Y}
variable (h : PreservesListAlgebras K L M) {F U : C} {N : ℕ} (R : RulePresentation F N)
local notation "S" => mappedRules K R
local notation "G" => graph h R
local notation "T" => derivations L R
local notation "T'" => derivations M (S)

def proofTuple (n : ℕ) : K.obj (finitePower (T).left n) ⟶ finitePower (T').left n :=
  (powerIso K (T).left n).hom ≫ finitePowerMap (proofIso h R).hom n

@[reassoc] theorem proofTuple_fst (n : ℕ) : proofTuple h R (n+2) ≫ prod.fst = K.map prod.fst ≫ proofTuple h R (n+1) := by
  simp [proofTuple, powerIso, finitePowerMap]
@[reassoc] theorem proofTuple_snd (n : ℕ) : proofTuple h R (n+2) ≫ prod.snd = K.map prod.snd ≫ (proofIso h R).hom := by
  simp [proofTuple, powerIso, finitePowerMap]

theorem arguments (n : ℕ) (x : U ⟶ finitePower (T).left n) :
    K.map (argumentsPath L R n x).1 ≫ (G).pathsIso.hom = (argumentsPath M (S) n (K.map x ≫ proofTuple h R n)).1 := by
  induction n with
  | zero =>
    change K.map ((L F).emptyWord U ≫ InternalGraphPaths.identityPath _ _ _ _) ≫ _ =
      (M (K.obj F)).emptyWord _ ≫ InternalGraphPaths.identityPath _ _ _ _
    rw [K.map_comp, Category.assoc, (G).mapIdentity, ← Category.assoc]
    exact congrArg (· ≫ _) ((h.compare F).map_empty (U := U))
  | succ n ih =>
    cases n with
    | zero =>
      change K.map (x ≫ proofPath L R) ≫ _ = (K.map x ≫ proofTuple h R 1) ≫ proofPath M (S)
      simp only [proofTuple, powerIso, Iso.refl_hom, finitePowerMap, Category.id_comp, K.map_comp,
        Category.assoc, proofIso_path]
    | succ n =>
      let z := K.map x ≫ proofTuple h R (n+2)
      have hf : z ≫ prod.fst = K.map (x ≫ prod.fst) ≫ proofTuple h R (n+1) := by
        simp [z, proofTuple_fst, K.map_comp]
      have hs : z ≫ prod.snd = K.map (x ≫ prod.snd) ≫ (proofIso h R).hom := by
        simp [z, proofTuple_snd, K.map_comp]
      let p := (argumentsPath L R (n+1) (x ≫ prod.fst)).1
      let q := (argumentsPath M (S) (n+1) (z ≫ prod.fst)).1
      have hp : K.map p ≫ (G).pathsIso.hom = q := by
        change _ = (argumentsPath M (S) (n+1) (z ≫ prod.fst)).1
        rw [hf]
        exact ih (x ≫ prod.fst)
      change K.map (InternalGraphPaths.compose _ _ _ _ p (prefixPath L R (p ≫ pathTarget L R) ((x ≫ prod.snd) ≫ proofPath L R)) (by simp [proofPath_source])) ≫ _ =
        InternalGraphPaths.compose _ _ _ _ q (prefixPath M (S) (q ≫ pathTarget M (S)) ((z ≫ prod.snd) ≫ proofPath M (S))) (by simp [proofPath_source])
      rw [(G).mapCompose]
      apply InternalGraphPaths.compose_congr
      · exact hp
      · rw [mapPrefix, ← hp, hs]
        simp only [K.map_comp, Category.assoc, (G).pathsIso_target, proofIso_path]
        rfl

def ruleInput (i : Fin (N+1)) : K.obj (R.ruleObject (T) i) ⟶ (S).ruleObject (T') i :=
  (ruleObjectIso K R (T) i).hom ≫ (S).ruleMap (proofFamilyIso h R).hom i

@[reassoc] theorem ruleInput_instance (i : Fin (N+1)) : ruleInput h R i ≫ pullback.fst _ _ = K.map (pullback.fst _ _) := by
  simp [ruleInput, RulePresentation.ruleMap_fst]
  exact ruleObjectIso_fst K R (T) i
@[reassoc] theorem ruleInput_premises (i : Fin (N+1)) :
    ruleInput h R i ≫ premiseTuple M (S) i = K.map (premiseTuple L R i) ≫ proofTuple h R i := by
  simp only [ruleInput, premiseTuple, proofTuple, Category.assoc, RulePresentation.ruleMap_snd]
  rw [← Category.assoc, ruleObjectIso_snd K R (T) i, Category.assoc]
  rfl

end CategoricalEssentialIncompleteness.V46.RuleStackBaseChange
