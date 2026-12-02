/-
Copyright (c) 2026 Florian Lengyel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florian Lengyel
-/
module

public import CategoricalEssentialIncompleteness.ForkEndpointInseparability
public import CategoricalEssentialIncompleteness.V46ForkTupleTuring

/-! # The endpoint diagonal argument for numerical separators

A proposed recursive separator determines a total program with outputs (1,0)
and (0,0). The diagonal tests these two outputs after applying the given
endpoint coproduct frame. -/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.RestrictionCategory CategoryTheory.CoprodStruct
open Encodable Denumerable Nat.Partrec
open scoped Classical
open FailureOfComposition.Kleene (eval)
namespace CategoricalEssentialIncompleteness.LocalConnectedness.EffectiveFork

open EnumerableCarriers (support val)

/-- A restriction idempotent fixes the outputs of any morphism which it fixes. -/
private theorem output_in_support {X Y : EnumerableCarriers.Carrier} {f : X ⟶ Y}
    {a : Idem Y} (h : f ≫ a.hom = f) {x y : ℕ} (hy : y ∈ val f x) : y ∈ support a := by
  have hcomp : y ∈ val (f ≫ a.hom) x := by rw [h]; exact hy
  obtain ⟨z, hz, hzy⟩ := (EnumerableCarriers.mem_val_comp _ _ _ _).mp hcomp
  obtain ⟨hza, he⟩ := (EnumerableCarriers.mem_val_idem a z y).mp hzy
  exact he ▸ hza

private theorem even_tag (n : ℕ) : 2*n ∈ support (summand0 natCarrier natCarrier) := by
  apply output_in_support (i0_summand0 natCarrier natCarrier) (x := n)
  change 2*n ∈ val (EnumerableCarriers.inl natCarrier natCarrier) n
  rw [EnumerableCarriers.val_inl_at _ _ n (Set.mem_univ _)]
  exact Part.mem_some _

private theorem odd_tag (n : ℕ) : 2*n+1 ∈ support (summand1 natCarrier natCarrier) := by
  apply output_in_support (i1_summand1 natCarrier natCarrier) (x := n)
  change 2*n+1 ∈ val (EnumerableCarriers.inr natCarrier natCarrier) n
  rw [EnumerableCarriers.val_inr_at _ _ n (Set.mem_univ _)]
  exact Part.mem_some _

private theorem graph_to_tag {x y : ℕ} (h : y ∈ endpointEval (Nat.pair x x)) :
    tagSplit y ∈ val (EnumerableCarriers.partialDiag natCarrier ≫
      endpointEvaluator ≫ endpointFrame.hom) x := by
  apply (EnumerableCarriers.mem_val_comp _ _ _ _).mpr
  refine ⟨Nat.pair x x, ?_, ?_⟩
  · apply (EnumerableCarriers.mem_partialPair_iff _ _ _ _).mpr
    simp only [Nat.unpair_pair]
    exact ⟨(mem_supportIdentity _ _ _).mpr ⟨Set.mem_univ _,rfl⟩,
      (mem_supportIdentity _ _ _).mpr ⟨Set.mem_univ _,rfl⟩⟩
  · apply (EnumerableCarriers.mem_val_comp _ _ _ _).mpr
    refine ⟨y,h,?_⟩
    exact (EnumerableCarriers.mem_totalFromFunction tagSplit tagSplit_computable
      (fun _ _ => sum_support _) y _).mpr ⟨Set.mem_univ _,rfl⟩

theorem diagonal_even_branch {x k z : ℕ}
    (h : Nat.pair (2*k) z ∈ endpointEval (Nat.pair x x)) : x ∈ support endpointPair0 := by
  rw [endpointPair0, EnumerableCarriers.support_pull]
  refine ⟨_,graph_to_tag h,?_⟩
  simpa [tagSplit] using even_tag (Nat.pair k z)

theorem diagonal_odd_branch {x k z : ℕ}
    (h : Nat.pair (2*k+1) z ∈ endpointEval (Nat.pair x x)) : x ∈ support endpointPair1 := by
  rw [endpointPair1, EnumerableCarriers.support_pull]
  refine ⟨_,graph_to_tag h,?_⟩
  simpa [tagSplit, Nat.add_div, Nat.add_mod] using odd_tag (Nat.pair k z)

private theorem diagonal_has_value {x : ℕ} {a : Idem (coprod natCarrier natCarrier)}
    (h : x ∈ support (Idem.pull (EnumerableCarriers.partialDiag natCarrier ≫
      endpointEvaluator ≫ endpointFrame.hom) a)) :
    ∃ y, y ∈ endpointEval (Nat.pair x x) := by
  rw [EnumerableCarriers.support_pull] at h
  obtain ⟨w,hw,_⟩ := h
  obtain ⟨z,hz,hw⟩ := (EnumerableCarriers.mem_val_comp _ _ _ _).mp hw
  obtain ⟨u,hu,_⟩ := (EnumerableCarriers.mem_val_comp _ _ _ _).mp hw
  obtain ⟨hl,hr⟩ := (EnumerableCarriers.mem_partialPair_iff _ _ _ _).mp hz
  have ha := ((mem_supportIdentity _ _ _).mp hl).2
  have hb := ((mem_supportIdentity _ _ _).mp hr).2
  have he : z = Nat.pair x x := by
    simpa only [ha,hb] using (Nat.pair_unpair z).symm
  exact ⟨u,he ▸ hu⟩

private theorem endpoint_sides_disjoint : Disjoint (support endpointPair0) (support endpointPair1) := by
  have hd : endpointPair0 ⊓ endpointPair1 = ⊥ := by
    rw [endpointPair0, endpointPair1, ← Idem.pull_inf, summands_disjoint, Idem.pull_bot]
  apply Set.disjoint_left.mpr
  intro x ha hb
  have both : x ∈ support (endpointPair0 ⊓ endpointPair1) := by
    rw [EnumerableCarriers.support_inf]
    exact ⟨ha,hb⟩
  simp only [hd,EnumerableCarriers.support_bot,Set.mem_empty_iff_false] at both

/-- The two numerical endpoint domains are the two possible first-coordinate parities
of values of the actual diagonal. -/
theorem endpoint_parity_domains (x : ℕ) :
    (x ∈ support endpointPair0 ↔ ∃ k z, Nat.pair (2*k) z ∈ endpointEval (Nat.pair x x)) ∧
    (x ∈ support endpointPair1 ↔ ∃ k z, Nat.pair (2*k+1) z ∈ endpointEval (Nat.pair x x)) := by
  constructor
  · refine ⟨?_, fun ⟨_,_,h⟩ => diagonal_even_branch h⟩
    intro hx
    obtain ⟨y,hy⟩ := diagonal_has_value (a := summand0 natCarrier natCarrier) hx
    rcases hz : Nat.unpair y with ⟨k,z⟩
    have h : Nat.pair k z = y := by simpa only [hz] using Nat.pair_unpair y
    rw [← h] at hy
    by_cases he : k % 2 = 0
    · exact ⟨k/2,z,by simpa only [show 2*(k/2)=k by omega] using hy⟩
    · have ho : k = 2*(k/2)+1 := by omega
      exact (Set.disjoint_left.mp endpoint_sides_disjoint hx (diagonal_odd_branch
        (k := k/2) (z := z) (by simpa only [← ho] using hy))).elim
  · refine ⟨?_, fun ⟨_,_,h⟩ => diagonal_odd_branch h⟩
    intro hx
    obtain ⟨y,hy⟩ := diagonal_has_value (a := summand1 natCarrier natCarrier) hx
    rcases hz : Nat.unpair y with ⟨k,z⟩
    have h : Nat.pair k z = y := by simpa only [hz] using Nat.pair_unpair y
    rw [← h] at hy
    by_cases he : k % 2 = 0
    · have hu : k = 2*(k/2) := by omega
      exact (Set.disjoint_left.mp endpoint_sides_disjoint (diagonal_even_branch
        (k := k/2) (z := z) (by simpa only [← hu] using hy)) hx).elim
    · exact ⟨k/2,z,by simpa only [show 2*(k/2)+1=k by omega] using hy⟩

open CategoricalEssentialIncompleteness.V46.ForkTupleEvaluation

/-- The partial value of the numerical tuple-span evaluator at these two actual points. -/
theorem endpoint_tuple_value (p x : ℕ × ℕ) :
    binaryValue endpointTau (Nat.pair p.1 p.2) (Nat.pair x.1 x.2) =
      endpointEval (Nat.pair (Nat.pair p.1 p.2) (Nat.pair x.1 x.2)) := by
  rw [endpointTau_value]
  simp only [endpointEval, Nat.unpair_pair]

/-- The two sets from the manuscript, using points of the two-dimensional endpoint. -/
theorem tuple_endpoint_parity_domains (x : ℕ × ℕ) :
    (Nat.pair x.1 x.2 ∈ support endpointPair0 ↔
      ∃ k z, Nat.pair (2*k) z ∈ binaryValue endpointTau (Nat.pair x.1 x.2) (Nat.pair x.1 x.2)) ∧
    (Nat.pair x.1 x.2 ∈ support endpointPair1 ↔
      ∃ k z, Nat.pair (2*k+1) z ∈ binaryValue endpointTau (Nat.pair x.1 x.2) (Nat.pair x.1 x.2)) := by
  rw [endpoint_tuple_value]
  exact endpoint_parity_domains _

/-- The actual binary-valued total function obtained from any recursive
candidate separator has a point of the endpoint universal program. -/
theorem separator_parameter (C : Set (ℕ × ℕ)) (hC : ComputablePred (· ∈ C)) :
    ∃ p : ℕ × ℕ, ∀ x : ℕ × ℕ,
      endpointEval (Nat.pair (Nat.pair p.1 p.2) (Nat.pair x.1 x.2)) =
        Part.some (if x ∈ C then Nat.pair 1 0 else Nat.pair 0 0) := by
  classical
  obtain ⟨d,hd,hs⟩ := ComputablePred.computable_iff.mp hC
  let g (n : ℕ) := cond (d (Nat.unpair n)) (Nat.pair 1 0) (Nat.pair 0 0)
  have hg : Computable g := (hd.comp Computable.unpair).cond (.const _) (.const _)
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg.partrec)
  refine ⟨(0,encode c), ?_⟩
  intro x
  have hx : x ∈ C ↔ d x = true := (congrFun hs x).to_iff
  simp only [endpointEval, Nat.unpair_pair, eval, ofNat_encode, hc]
  cases h : d x <;> simp [g, Nat.unpair_pair, hx, h]

/-- Neither endpoint permits the indicated recursive separation. -/
theorem endpoint_no_recursive_separator (C : Set (ℕ × ℕ)) (hC : ComputablePred (· ∈ C))
    (hp : {x : ℕ × ℕ | Nat.pair x.1 x.2 ∈ support endpointPair0} ⊆ C)
    (hn : Disjoint C {x : ℕ × ℕ | Nat.pair x.1 x.2 ∈ support endpointPair1}) : False := by
  classical
  obtain ⟨p,hs⟩ := separator_parameter C hC
  by_cases h : p ∈ C
  · have hdiag := hs p
    simp only [ite_eq_left h] at hdiag
    apply Set.disjoint_left.mp hn h
    exact diagonal_odd_branch (k := 0) (z := 0) (Part.eq_some_iff.mp hdiag)
  · have hdiag := hs p
    simp only [ite_eq_right h] at hdiag
    apply h
    exact hp (diagonal_even_branch (k := 0) (z := 0) (Part.eq_some_iff.mp hdiag))

end CategoricalEssentialIncompleteness.LocalConnectedness.EffectiveFork
