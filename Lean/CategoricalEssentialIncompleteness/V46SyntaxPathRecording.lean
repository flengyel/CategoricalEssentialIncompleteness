/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46SyntaxStackEdges
public import CategoricalEssentialIncompleteness.V46SyntacticSyntaxPrimitiveParser

/-! # Recording the lower stack at every constructor in Proposition 6.5 -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FailureOfComposition.CodedObjectMembership
namespace CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
open SyntacticPredicates SyntacticSyntax SyntacticSyntax.Coding SyntacticSyntax.Postfix
variable (a b : RawPolynomial)
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The parser has just pushed its output sort. Its tail is the lower stack of the edge. -/
def lowerAt (w i : M) : M := sndIdx (statusSort (runPrefix a b w (i+1) 1) - 1)

def lowerGraph : 𝚺₁.Semisentence 3 := let P := prefixGraph a b
  .mkSigma “o w i. ∃ state sorts stack, !P.val state (i + 1) w 1 ∧
    !statusSortGraph.val sorts state ∧ !subDef.val stack sorts 1 ∧ !sndIdxDef.val o stack”

@[simp] theorem lowerGraph_eval (o w i : M) : (lowerGraph a b).val.Evalb ![o,w,i] ↔ o = lowerAt a b w i := by
  have sub (s t v : M) : subDef.val.Evalb ![v,s,t] ↔ v = s-t := sub_defined.iff
  have snd (s v : M) : sndIdxDef.val.Evalb ![v,s] ↔ v = sndIdx s := sndIdx_defined.iff
  simp [lowerGraph,lowerAt,sub,snd]

instance lower_defined : 𝚺₁-Function₂ (lowerAt a b : M → M → M) via lowerGraph a b := .mk fun v => by
  have hv : ![v 0,v 1,v 2] = v := (Matrix.fun_eq_vec_three v).symm
  simpa only [hv,Fin.succ_zero_eq_one,Fin.succ_one_eq_two] using lowerGraph_eval a b (v 0) (v 1) (v 2)

instance lower_definable : 𝚺₁-Function₂ (lowerAt a b : M → M → M) := (lower_defined a b).to_definable
instance lower_definable' (Γ n) : Γ-[n+1]-Function₂ (lowerAt a b : M → M → M) :=
  (lower_definable a b).of_sigmaOne

def recordingBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “o raw w. o = 0”
  succ := let L := lowerGraph a b
    .mkSigma “o prev i raw w. ∃ r s e, !nthDef.val r raw i ∧ !L.val s w i ∧
      !pairDef.val e r s ∧ !concatDef.val o prev e”

def recording : PR.Construction M (recordingBlueprint a b) where
  zero _ := 0
  succ v i prev := concat prev ⟪nth (v 0) i,lowerAt a b (v 1) i⟫
  zero_defined := .mk fun _ => by simp [recordingBlueprint]
  succ_defined := .mk fun _ => by simp [recordingBlueprint]

def recordPrefix (raw w n : M) : M := (recording a b).result ![raw,w] n

def lengthLast (G : 𝚺₁.Semisentence 4) : 𝚺₁.Semisentence 4 :=
  .mkSigma “o raw w n. !G.val o n raw w”

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem lengthLast_eval (G : 𝚺₁.Semisentence 4) (v : Fin 4 → M) :
    (lengthLast G).val.Evalb v ↔ G.val.Evalb ![v 0, v 3, v 1, v 2] := by
  simp [lengthLast]

def prefixEdgesGraph : 𝚺₁.Semisentence 4 := lengthLast (recordingBlueprint a b).resultDef

@[simp] theorem prefixEdgesGraph_eval (v : Fin 4 → M) :
    (prefixEdgesGraph a b).val.Evalb v ↔ v 0 = recordPrefix a b (v 1) (v 2) (v 3) := by
  apply (lengthLast_eval _ v).trans
  have h := (recording (M := M) a b).result_defined_iff ![v 0, v 3, v 1, v 2]
  have hp : (fun j : Fin 2 => ![v 0, v 3, v 1, v 2] j.succ.succ) = ![v 1, v 2] := by
    funext j
    fin_cases j <;> rfl
  simpa only [recordPrefix, Matrix.cons_val_zero, Matrix.cons_val_one, hp] using h

instance prefix_defined : 𝚺₁-Function₃ (recordPrefix a b : M → M → M → M) via prefixEdgesGraph a b :=
  .mk (prefixEdgesGraph_eval a b)
instance prefix_definable : 𝚺₁-Function₃ (recordPrefix a b : M → M → M → M) := (prefix_defined a b).to_definable
instance prefix_definable' (Γ n) : Γ-[n+1]-Function₃ (recordPrefix a b : M → M → M → M) :=
  (prefix_definable a b).of_sigmaOne

@[simp] theorem prefix_start (raw w : M) : recordPrefix a b raw w 0 = 0 := by simp [recordPrefix,recording]
@[simp] theorem prefix_next (raw w i : M) : recordPrefix a b raw w (i+1) =
    concat (recordPrefix a b raw w i) ⟪nth raw i,lowerAt a b w i⟫ := by simp [recordPrefix,recording]

@[simp] theorem length_prefix (raw w n : M) : len (recordPrefix a b raw w n) = n := by
  induction n using ISigma1.pi1_succ_induction
  · definability
  case zero => simp
  case succ n ih => simp [ih]

theorem entry_prefix (raw w n i : M) (hi : i < n) :
    nth (recordPrefix a b raw w n) i = ⟪nth raw i,lowerAt a b w i⟫ := by
  induction n using ISigma1.pi1_succ_induction generalizing i
  · definability
  case zero => simp at hi
  case succ n ih =>
    rcases lt_or_eq_of_le (Arithmetic.lt_succ_iff_le.mp hi) with h | he
    · rw [prefix_next,concat_nth_lt _ _ (by simpa using h),ih _ h]
    · subst i
      rw [prefix_next]
      simpa only [length_prefix] using
        concat_nth_len (recordPrefix a b raw w n) ⟪nth raw n,lowerAt a b w n⟫

end CategoricalEssentialIncompleteness.V46.SyntaxLabelRecords.StackEdges
