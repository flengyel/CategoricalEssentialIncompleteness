module

public import CategoricalEssentialIncompleteness.V46PrefixedRuleActions

/-! # Evaluating the ordered premise paths of a rule

Starting from the empty list, its first `n` premise paths leave exactly
the ordered list of the evaluated premises, including the empty list
when the rule has arity zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
open InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]

theorem InternalGraphPaths.Action.evaluate_edge {E V I U : D} (L : StableListAlgebra E) (M : StableListAlgebra V)
    {s t : E ⟶ V} {ρ : I ⟶ V} (A : Action s t ρ) (e : U ⟶ E) (i : U ⟶ I) (h : e ≫ s = i ≫ ρ) :
    Action.evaluate L M A (e ≫ edgePath L M s t) i (by simpa using h) = A.applyEdge e i h := by
  let q := (e ≫ t) ≫ identityPath L M s t
  have he : e ≫ t = q ≫ InternalGraphPaths.source L M s t := by simp [q]
  have hc : compose L M s t (e ≫ edgePath L M s t) q (by simpa using he) = e ≫ edgePath L M s t := by
    apply hom_ext L M s t <;> simp [q, StableListAlgebra.emptyWord]
    exact L.concat_empty _
  apply (Action.evaluate_congr L M A hc.symm rfl).trans
  apply (Action.evaluate_edge_first L M A q e i h he).trans
  exact Action.evaluate_identity L M A _ _ _

namespace RuleStackPaths
variable (lists : (X : D) → StableListAlgebra X) {F : D} {N : ℕ} (R : RulePresentation F N)
variable (B : Endofunctor.Algebra R.inference) {U : D}

abbrev actOn (p : U ⟶ path lists R) (w : U ⟶ (lists B.a.left).algebra.carrier)
    (h : p ≫ pathSource lists R = w ≫ labels lists R B) :=
  Action.evaluate _ _ (action lists R B) p w h

theorem evaluate_proof (u : U ⟶ (derivations lists R).left) :
    actOn lists R B (u ≫ proofPath lists R) ((lists B.a.left).emptyWord U) (by
      rw [Category.assoc, proofPath_source, StableListAlgebra.comp_emptyWord, labels, StableListAlgebra.empty_mapEntries]) =
      (u ≫ evalProof lists R B) ≫ (lists B.a.left).singleton := by
  have he : resultWord lists R B = actOn lists R B (proofPath lists R) ((lists B.a.left).emptyWord _) (by
      rw [proofPath_source, labels, StableListAlgebra.empty_mapEntries]) := rfl
  have h := congrArg (u ≫ ·) (resultWord_singleton lists R B)
  rw [he, actOn, Action.comp_evaluate] at h
  apply Eq.trans _ (h.trans (Category.assoc _ _ _).symm)
  exact Action.evaluate_congr _ _ _ rfl ((lists B.a.left).comp_emptyWord u).symm

def premiseValues (n : ℕ) (x : U ⟶ finitePower (derivations lists R).left n) : U ⟶ (lists B.a.left).algebra.carrier :=
  x ≫ finitePowerMap (evalProof lists R B) n ≫ premisesWord lists B.a.left n

theorem premiseValues_succ (n : ℕ) (x : U ⟶ finitePower (derivations lists R).left (n+2)) :
    premiseValues lists R B (n+2) x = (lists B.a.left).concat (premiseValues lists R B (n+1) (x ≫ prod.fst))
      (((x ≫ prod.snd) ≫ evalProof lists R B) ≫ (lists B.a.left).singleton) := by
  simp [premiseValues, finitePowerMap, premisesWord, StableListAlgebra.concat, prod.comp_lift_assoc]

theorem evaluate_arguments (n : ℕ) (x : U ⟶ finitePower (derivations lists R).left n) :
    actOn lists R B (argumentsPath lists R n x).1 ((lists B.a.left).emptyWord U) (by
      rw [(argumentsPath lists R n x).2.1, labels, StableListAlgebra.empty_mapEntries]) = premiseValues lists R B n x := by
  induction n with
  | zero =>
    change Action.evaluate _ _ _ (_ ≫ identityPath _ _ _ _) _ _ = x ≫ 𝟙 _ ≫ (lists B.a.left).algebra.nil
    rw [Action.evaluate_identity, Category.id_comp]
    exact congrArg (· ≫ _) (terminalIsTerminal.hom_ext _ _)
  | succ n ih =>
    cases n with
    | zero => simpa only [argumentsPath, premiseValues, finitePowerMap, premisesWord, Category.assoc] using evaluate_proof lists R B x
    | succ n =>
      let L := lists B.a.left
      let a := argumentsPath lists R (n+1) (x ≫ prod.fst)
      let v := premiseValues lists R B (n+1) (x ≫ prod.fst)
      let u := x ≫ prod.snd
      let t := u ≫ proofPath lists R
      have h₀ : t ≫ pathSource lists R = L.emptyWord U ≫ labels lists R B := by
        simp [t, proofPath_source, labels, L]
      have ha : a.1 ≫ pathSource lists R = L.emptyWord U ≫ labels lists R B := by
        rw [a.2.1, labels, StableListAlgebra.empty_mapEntries]
      have hi : actOn lists R B a.1 (L.emptyWord U) ha = v := ih _
      have hv : v ≫ labels lists R B = a.1 ≫ pathTarget lists R := by
        rw [← hi]
        exact Action.evaluate_over _ _ _ _ _ _
      let q := prefixPath lists R (a.1 ≫ pathTarget lists R) t
      have hq : a.1 ≫ pathTarget lists R = q ≫ pathSource lists R := by
        simp [q, t, proofPath_source]
      change Action.evaluate _ _ _ (compose _ _ _ _ a.1 q hq) _ _ = _
      rw [Action.evaluate_compose _ _ _ _ _ _ ha hq, premiseValues_succ]
      have e : t ≫ pathSource lists R = L.emptyWord U ≫ labels lists R B := h₀
      apply Eq.trans _ ((evaluate_prefix lists R B v (L.emptyWord U) t e).trans _)
      · apply Action.evaluate_congr
        · exact congrArg (fun z => prefixPath lists R z t) hv.symm
        · exact hi.trans (L.concat_empty v).symm
      · exact congrArg (L.concat v) (evaluate_proof lists R B u)

end RuleStackPaths
end CategoricalEssentialIncompleteness.V46
