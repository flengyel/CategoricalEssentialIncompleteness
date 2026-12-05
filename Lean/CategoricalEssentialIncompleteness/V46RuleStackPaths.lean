module

public import CategoricalEssentialIncompleteness.V46CategoricalListLaws
public import CategoricalEssentialIncompleteness.V46Inference

/-! # The internal graph of stacks in Appendix A.1

A path from `a` to `b` carries an ordered word of edges. The list of sources followed
by `b` equals `a` followed by the list of targets. This equalizer records both ends
and every adjacency, including the endpoint equation of the empty path.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
open CategoryTheory CategoryTheory.Limits
namespace CategoricalEssentialIncompleteness.V46
namespace StableListAlgebra

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V X : D} (L : StableListAlgebra E) (M : StableListAlgebra V)

/-- Apply `f` to the entries of the word in order. -/
def mapEntries (f : E ⟶ V) : L.algebra.carrier ⟶ M.algebra.carrier :=
  L.algebra.fold L.initial ⟨M.algebra.carrier, M.algebra.nil,
    prod.map f (𝟙 _) ≫ M.algebra.cons⟩

@[simp, reassoc] theorem mapEntries_nil (f : E ⟶ V) :
    L.algebra.nil ≫ L.mapEntries M f = M.algebra.nil :=
  L.algebra.fold_nil L.initial _

@[reassoc] theorem mapEntries_cons (f : E ⟶ V) :
    L.algebra.cons ≫ L.mapEntries M f =
      prod.map f (L.mapEntries M f) ≫ M.algebra.cons := by
  change L.algebra.cons ≫ L.algebra.fold L.initial _ = _
  rw [ListAlgebra.fold_cons]
  dsimp only
  simp only [prod.map_map_assoc, Category.id_comp, Category.comp_id, mapEntries]

@[simp, reassoc] theorem singleton_mapEntries (f : E ⟶ V) :
    L.singleton ≫ L.mapEntries M f = f ≫ M.singleton := by
  simp [singleton, mapEntries_cons, prod.lift_map_assoc, prod.comp_lift_assoc, Category.assoc]

theorem mapEntries_id : L.mapEntries L (𝟙 E) = 𝟙 _ := by
  symm
  apply L.algebra.fold_unique L.initial
    ⟨L.algebra.carrier, L.algebra.nil, prod.map (𝟙 E) (𝟙 _) ≫ L.algebra.cons⟩ (𝟙 _)
  · simp
  · simp

@[reassoc] theorem mapEntries_comp {W : D} (N : StableListAlgebra W) (f : E ⟶ V)
    (g : V ⟶ W) : L.mapEntries M f ≫ M.mapEntries N g = L.mapEntries N (f ≫ g) := by
  apply L.algebra.fold_unique L.initial
    ⟨N.algebra.carrier, N.algebra.nil, prod.map (f ≫ g) (𝟙 _) ≫ N.algebra.cons⟩
    (L.mapEntries M f ≫ M.mapEntries N g)
  · change L.algebra.nil ≫ L.mapEntries M f ≫ M.mapEntries N g = N.algebra.nil
    rw [← Category.assoc, mapEntries_nil, mapEntries_nil]
  · dsimp only
    simp only [mapEntries_cons_assoc, mapEntries_cons, prod.map_map_assoc,
      Category.id_comp, Category.comp_id]

/-- Replace every entry of a word by its parameter, preserving its length. -/
def repeatParameter : V ⨯ L.algebra.carrier ⟶ M.algebra.carrier :=
  L.parameterFold (terminal.from V ≫ M.algebra.nil)
    (prod.lift prod.fst (prod.snd ≫ prod.snd) ≫ M.algebra.cons)

theorem repeatParameter_nil {T : D} (x : T ⟶ V) :
    prod.lift x (terminal.from T ≫ L.algebra.nil) ≫ L.repeatParameter M =
      terminal.from T ≫ M.algebra.nil := by
  have h := congrArg (x ≫ ·) (L.parameterFold_nil (terminal.from V ≫ M.algebra.nil)
    (prod.lift prod.fst (prod.snd ≫ prod.snd) ≫ M.algebra.cons))
  simpa [parameterNil, repeatParameter, prod.comp_lift_assoc, Category.assoc] using h

theorem repeatParameter_cons {T : D} (x : T ⟶ V) (e : T ⟶ E)
    (w : T ⟶ L.algebra.carrier) :
    prod.lift x (prod.lift e w ≫ L.algebra.cons) ≫ L.repeatParameter M =
      prod.lift x (prod.lift x w ≫ L.repeatParameter M) ≫ M.algebra.cons := by
  have h := congrArg (prod.lift x (prod.lift e w) ≫ ·)
    (L.parameterFold_cons (terminal.from V ≫ M.algebra.nil)
      (prod.lift prod.fst (prod.snd ≫ prod.snd) ≫ M.algebra.cons))
  simpa [parameterCons, parameterRec, repeatParameter, prod.comp_lift_assoc,
    prod.lift_map_assoc, Category.assoc] using h

end StableListAlgebra

namespace SliceLists
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {P E : D} (L : StableListAlgebra E) (M : StableListAlgebra P) (p : E ⟶ P)

/-- A word lies over a parameter when each of its letters lies over that parameter
(Maietti, §3.8). -/
def family : Over P :=
  Over.mk (equalizer.ι (prod.snd ≫ L.mapEntries M p) (L.repeatParameter M) ≫ prod.fst)

def word : (family L M p).left ⟶ L.algebra.carrier :=
  equalizer.ι (prod.snd ≫ L.mapEntries M p) (L.repeatParameter M) ≫ prod.snd

@[reassoc] theorem condition :
    word L M p ≫ L.mapEntries M p =
      prod.lift (family L M p).hom (word L M p) ≫ L.repeatParameter M := by
  simpa [word, family, ← prod.comp_lift_assoc, Category.assoc] using
    equalizer.condition (prod.snd ≫ L.mapEntries M p) (L.repeatParameter M)

def lift {T : D} (x : T ⟶ P) (w : T ⟶ L.algebra.carrier)
    (h : w ≫ L.mapEntries M p = prod.lift x w ≫ L.repeatParameter M) :
    T ⟶ (family L M p).left :=
  equalizer.lift (prod.lift x w) (by simpa using h)

@[simp, reassoc] theorem lift_parameter {T : D} (x : T ⟶ P) (w h) :
    lift L M p x w h ≫ (family L M p).hom = x := by simp [lift, family]

@[simp, reassoc] theorem lift_word {T : D} (x : T ⟶ P) (w h) :
    lift L M p x w h ≫ word L M p = w := by simp [lift, word]

/-- The list constructors in the slice with the prescribed alphabet `p`. -/
def algebra : ListAlgebra (Over.mk p) where
  carrier := family L M p
  nil := Over.homMk
    (lift L M p (⊤_ (Over P)).hom (terminal.from _ ≫ L.algebra.nil) (by
      rw [Category.assoc, StableListAlgebra.mapEntries_nil, StableListAlgebra.repeatParameter_nil]))
    (by simp)
  cons := by
    let Q := Over.mk p ⨯ family L M p
    let e : Q.left ⟶ E := (prod.fst : Q ⟶ Over.mk p).left
    let t : Q.left ⟶ (family L M p).left := (prod.snd : Q ⟶ family L M p).left
    have he : e ≫ p = Q.hom := Over.w (prod.fst : Q ⟶ Over.mk p)
    have ht : t ≫ (family L M p).hom = Q.hom := Over.w (prod.snd : Q ⟶ family L M p)
    have h : (prod.lift e (t ≫ word L M p) ≫ L.algebra.cons) ≫ L.mapEntries M p =
        prod.lift Q.hom (prod.lift e (t ≫ word L M p) ≫ L.algebra.cons) ≫ L.repeatParameter M := by
      rw [StableListAlgebra.repeatParameter_cons, Category.assoc,
      StableListAlgebra.mapEntries_cons, prod.lift_map_assoc, he, Category.assoc, condition]
      simp [prod.comp_lift_assoc, ht]
    exact Over.homMk (lift L M p Q.hom _ h) (lift_parameter L M p Q.hom _ h)

end SliceLists

namespace InternalGraphPaths
variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable {E V : D} (L : StableListAlgebra E) (M : StableListAlgebra V)
variable (s t : E ⟶ V)

/-- A candidate path has a source, target, and word of edges, in that order. -/
abbrev candidate := (V ⨯ V) ⨯ L.algebra.carrier

def sources : candidate (V := V) L ⟶ M.algebra.carrier :=
  prod.lift (prod.fst ≫ prod.snd ≫ M.singleton) (prod.snd ≫ L.mapEntries M s) ≫
    M.appendParameterValue

def targets : candidate (V := V) L ⟶ M.algebra.carrier :=
  prod.lift (prod.fst ≫ prod.fst) (prod.snd ≫ L.mapEntries M t) ≫ M.algebra.cons

def paths : D := equalizer (sources L M s) (targets L M t)

def endpoints : paths L M s t ⟶ V ⨯ V := equalizer.ι _ _ ≫ prod.fst

def word : paths L M s t ⟶ L.algebra.carrier := equalizer.ι _ _ ≫ prod.snd

def lift {X : D} (a b : X ⟶ V) (w : X ⟶ L.algebra.carrier)
    (h : prod.lift (b ≫ M.singleton) (w ≫ L.mapEntries M s) ≫ M.appendParameterValue =
      prod.lift a (w ≫ L.mapEntries M t) ≫ M.algebra.cons) : X ⟶ paths L M s t :=
  equalizer.lift (prod.lift (prod.lift a b) w) (by
    simpa [sources, targets, prod.comp_lift_assoc, Category.assoc] using h)

@[simp, reassoc] theorem lift_endpoints {X : D} (a b : X ⟶ V) (w h) :
    lift L M s t a b w h ≫ endpoints L M s t = prod.lift a b := by simp [lift, endpoints]

@[simp, reassoc] theorem lift_word {X : D} (a b : X ⟶ V) (w h) :
    lift L M s t a b w h ≫ word L M s t = w := by simp [lift, word]

def identityPath : V ⟶ paths L M s t :=
  lift L M s t (𝟙 _) (𝟙 _) (terminal.from _ ≫ L.algebra.nil) (by
    simp [Category.assoc, StableListAlgebra.singleton])

def edgePath : E ⟶ paths L M s t :=
  lift L M s t s t L.singleton (by
    simp only [StableListAlgebra.singleton_mapEntries]
    simp [StableListAlgebra.singleton, prod.comp_lift_assoc])

end InternalGraphPaths
namespace RuleStackPaths

variable {D : Type u} [Category.{v} D] [Regular D] [FinitaryExtensive D]
variable (lists : (X : D) → StableListAlgebra X) {F : D} {N : ℕ} (R : RulePresentation F N)

/-- Translate the chosen left-associated ordered power into a list in the same order. -/
def premisesWord (F : D) : (n : ℕ) → finitePower F n ⟶ (lists F).algebra.carrier
  | 0 => (lists F).algebra.nil
  | 1 => (lists F).singleton
  | n + 2 => prod.lift (prod.snd ≫ (lists F).singleton)
      (prod.fst ≫ premisesWord F (n+1)) ≫ (lists F).appendParameterValue

abbrev stack := (lists F).algebra.carrier

def edge (i : Fin (N+1)) := R.instances i ⨯ stack (F := F) lists

def source : ∐ (edge lists R) ⟶ stack (F := F) lists :=
  Sigma.desc fun i =>
    prod.lift (prod.fst ≫ R.premises i ≫ premisesWord lists F i)
      prod.snd ≫ (lists F).appendParameterValue

def target : ∐ (edge lists R) ⟶ stack (F := F) lists :=
  Sigma.desc fun i =>
    prod.lift (prod.fst ≫ R.conclusion i ≫ (lists F).singleton)
      prod.snd ≫ (lists F).appendParameterValue

/-- A derivation of a judgment is a path from the empty stack to its singleton stack. -/
def derivations : Over F :=
  Over.mk (pullback.snd
    (InternalGraphPaths.endpoints (lists (∐ (edge lists R))) (lists (stack (F := F) lists))
      (source lists R) (target lists R))
    (prod.lift (terminal.from F ≫ (lists F).algebra.nil) (lists F).singleton))

/-- An arity-zero instance starts a one-edge path independently of the judgment object. -/
def nullaryPath : R.instances 0 ⟶ (derivations lists R).left := by
  let L := lists F
  let E := ∐ (edge lists R)
  let M := lists (stack (F := F) lists)
  let e : R.instances 0 ⟶ E := prod.lift (𝟙 _) (terminal.from _ ≫ L.algebra.nil) ≫
    Sigma.ι (edge lists R) 0
  have hs : e ≫ source lists R = terminal.from _ ≫ L.algebra.nil := by
    simp [e, source, premisesWord, prod.comp_lift_assoc, Category.assoc, L]
    exact congrArg (· ≫ (lists F).algebra.nil) (terminalIsTerminal.hom_ext _ _)
  have ht : e ≫ target lists R = R.conclusion 0 ≫ L.singleton := by
    simp [e, target, prod.comp_lift_assoc, Category.assoc, L]
  refine pullback.lift
    (e ≫ InternalGraphPaths.edgePath (lists E) M (source lists R) (target lists R))
    (R.conclusion 0) ?_
  rw [Category.assoc]
  change e ≫ InternalGraphPaths.lift _ _ _ _ _ _ _ _ ≫ _ = _
  rw [InternalGraphPaths.lift_endpoints]
  simp [prod.comp_lift, hs, ht, L]

@[simp, reassoc] theorem nullaryPath_conclusion :
    nullaryPath lists R ≫ (derivations lists R).hom = R.conclusion 0 :=
  pullback.lift_snd _ _ _

end RuleStackPaths
end CategoricalEssentialIncompleteness.V46
