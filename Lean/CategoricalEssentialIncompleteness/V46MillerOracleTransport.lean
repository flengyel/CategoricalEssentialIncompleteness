/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.V46MillerUnanimity

/-! # Changing the coding of an oracle program

For Lemma 9.1, a compiler translates computable changes of input, oracle queries and
outputs while preserving divergence.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Encodable
namespace CategoricalEssentialIncompleteness.V46.Miller.Coding
open OracleProgram

/-- Relabel the read instruction and the output instruction, leaving continuations alone. -/
def directive (query output : ℕ → ℕ) (z : ℕ) : ℕ :=
  (Nat.unpair z).1.casesOn (Nat.pair 0 (output (Nat.unpair z).2))
    (fun k => Nat.pair ((query k).succ) (Nat.unpair z).2)

theorem directive_computable {query output : ℕ → ℕ}
    (hq : Computable query) (ho : Computable output) :
    Computable (directive query output) := by
  apply Computable.nat_casesOn (Computable.fst.comp Computable.unpair)
    (Primrec₂.natPair.to_comp.comp (Computable.const 0)
      (ho.comp (Computable.snd.comp Computable.unpair)))
  exact (Primrec₂.natPair.to_comp.comp
    (Primrec.succ.to_comp.comp (hq.comp Computable.snd))
    (Computable.snd.comp (Computable.unpair.comp Computable.fst))).to₂

private theorem code_of {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Code, ∀ n, c.eval n = Part.some (f n) :=
  by
    obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf)
    exact ⟨c, fun n => congrFun hc n⟩

private theorem execute_directive (q out : ℕ → ℕ) (p : Bits) (z : ℕ) :
    execute (oracle p) (directive q out z) =
       (execute (oracle (p ∘ q)) z).map (Sum.map out id) := by
  unfold directive execute
  cases h : (Nat.unpair z).1 <;> simp [Nat.unpair_pair, oracle]

private theorem fix_output (f : ℕ → Part (ℕ ⊕ ℕ)) (out : ℕ → ℕ) (s : ℕ) :
    PFun.fix (fun t => (f t).map (Sum.map out id)) s = (PFun.fix f s).map out := by
  apply Part.ext
  intro y
  rw [Part.mem_map_iff]
  constructor
  · intro hy
    refine PFun.fixInduction' (C := fun t => ∃ x, x ∈ PFun.fix f t ∧ out x = y) hy ?_ ?_
    · intro t h
      obtain ⟨a, ha, he⟩ := (Part.mem_map_iff _).mp h
      cases a with
      | inl x => exact ⟨x, PFun.fix_stop ha, Sum.inl.inj he⟩
      | inr _ => cases he
    · intro t t' _ h ih
      obtain ⟨a, ha, he⟩ := (Part.mem_map_iff _).mp h
      cases a with
      | inl _ => cases he
      | inr u =>
        have he' : u = t' := Sum.inr.inj he
        subst t'
        obtain ⟨x, hx, heq⟩ := ih
        exact ⟨x, PFun.mem_fix_iff.mpr (.inr ⟨u, ha, hx⟩), heq⟩
  · rintro ⟨x, hx, rfl⟩
    refine PFun.fixInduction'
      (C := fun t => out x ∈ PFun.fix (fun v => (f v).map (Sum.map out id)) t) hx ?_ ?_
    · intro t h
      exact PFun.fix_stop ((Part.mem_map_iff _).mpr ⟨Sum.inl x, h, rfl⟩)
    · intro t t' _ h ih
      exact PFun.mem_fix_iff.mpr (.inr ⟨t',
        (Part.mem_map_iff _).mpr ⟨Sum.inr t', h, rfl⟩, ih⟩)

/-- Compile independent computable changes of input, oracle addresses and output. -/
theorem compiler {input query output : ℕ → ℕ} (hi : Computable input)
    (hq : Computable query) (ho : Computable output) :
    ∃ tr : ℕ → ℕ, Computable tr ∧ ∀ e p n,
      numberedEval (tr e) p n = (numberedEval e (p ∘ query) (input n)).map output := by
  obtain ⟨a,ha⟩ := code_of (Primrec₂.natPair.to_comp.comp
    (hi.comp (Computable.fst.comp Computable.unpair)) (Computable.snd.comp Computable.unpair))
  obtain ⟨b,hb⟩ := code_of (directive_computable hq ho)
  let recode (c : Code) : Code := .comp b (.comp c a)
  have hcode : Computable recode := Nat.Partrec.Code.primrec₂_comp.to_comp.comp
    (Computable.const b)
      (Nat.Partrec.Code.primrec₂_comp.to_comp.comp Computable.id (Computable.const a))
  refine ⟨fun e => encode (recode (Denumerable.ofNat Code e)),
    Computable.encode.comp (hcode.comp (Computable.ofNat Code)), ?_⟩
  intro e p n
  rw [numberedEval_encode]
  let c := Denumerable.ofNat Code e
  have he (s : ℕ) : step (recode c) (oracle p) n s =
      (step c (oracle (p ∘ query)) (input n) s).map (Sum.map output id) := by
    change (((a.eval (Nat.pair n s)).bind c.eval).bind b.eval).bind (execute (oracle p)) =
      ((c.eval (Nat.pair (input n) s)).bind (execute (oracle (p ∘ query)))).map (Sum.map output id)
    rw [ha, Nat.unpair_pair, Part.bind_some, Part.bind_assoc, Part.map_bind]
    apply congrArg (fun k => (c.eval (Nat.pair (input n) s)).bind k)
    funext z
    rw [hb, Part.bind_some]
    exact execute_directive query output p z
  change PFun.fix (step (recode c) (oracle p) n) 0 =
    (PFun.fix (step c (oracle (p ∘ query)) (input n)) 0).map output
  rw [funext he, fix_output]

end CategoricalEssentialIncompleteness.V46.Miller.Coding
