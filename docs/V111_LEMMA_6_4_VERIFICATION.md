# Lean verification of Lemma 6.4 in v111

For a binary $\Sigma_1$ formula $L(x,w)$ and a fixed family of unary $\Sigma_1$ formulas $D_j$ indexed by $j<m$, Lean checked that PA proves the finite-sequence membership equivalence for the entry condition $\bigvee_{j<m}(L(x,\bar j)\land D_j(x))$. The theorem takes no hypothesis of totality, uniqueness or a bound on the second argument of $L$. Its model version quantifies over every PA model and every sequence code in that model. [Definitions and theorems](../Lean/CategoricalEssentialIncompleteness/V46SelectorGraph.lean) · [Statement checks](../Lean/CategoricalEssentialIncompleteness/V46FiniteSortAndGraphChecks.lean)

## Sources and scope

The project sources and Lake configuration used by the check match [commit `cc9e9312`](https://github.com/flengyel/CategoricalEssentialIncompleteness/commit/cc9e93120016ca419e5b4ceec407ec9a707b5772) with the v111 documentation change to `V46SelectorGraph.lean`. The compiler was Lean 4.35.0-rc2, commit `11acb17ec6b07a8f9e9173e6845197929540936b`, on x86-64 Linux. All 16 dependency checkouts matched the [Lake manifest](../Lean/lake-manifest.json), SHA-256 `dd5f7f867d71fe154419da53bf44efc1b981c7f395ad2eb899bca923d27626a3`.

| File under `Lean/CategoricalEssentialIncompleteness/` | SHA-256 |
|---|---|
| `V46FiniteSigmaOne.lean` | `36ceba234a6112b9132057a56c5cca438c8aae40e5e6e22df237925dc62c5a2d` |
| `V46SelectorGraph.lean` | `cfdeb18de9b539aaad249147b012e8adcb76104a88307ddd3b66765f01e422ad` |
| `V46FiniteSortAndGraphChecks.lean` | `e640c161b650a312a5bb0b6e22ce9207ef5471190c8bf907565ec129995436b0` |

## Kernel and axiom checks

From `Lean/`, the following commands completed successfully.

```sh
lake build +CategoricalEssentialIncompleteness.V46FiniteSortAndGraphChecks
export LEAN_NUM_THREADS=1
for m in V46FiniteSigmaOne V46SelectorGraph V46FiniteSortAndGraphChecks; do
  lake env leanchecker -v "CategoricalEssentialIncompleteness.$m" || exit 1
done
```

Lake completed 1,490 jobs. The build emitted two existing style warnings, one for spacing in `V46FiniteBooleanPowers.lean` and one for line length in `V46FiniteSortAndGraphChecks.lean`. All three kernel replays exited zero.

For the empty family, an additional check proved that the membership formula holds precisely for the empty sequence code in every PA model. The five axiom queries each reported exactly `propext`, `Classical.choice` and `Quot.sound`. The following command exited zero.

```sh
lake env lean --memory=4096 -DwarningAsError=true --stdin <<'LEAN'
import CategoricalEssentialIncompleteness.V46FiniteSortAndGraphChecks
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open CategoricalEssentialIncompleteness.V46.FiniteSigmaOne

example (L : 𝚺₁.Semisentence 2) (D : Fin 0 → Carrier)
    {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (a : M) :
    (finiteMembership (selectedEntry L D)).val.Evalb ![a] ↔ a = 0 := by
  rw [selected_entries_model, ← len_zero_iff_eq_nil]
  constructor
  · intro h
    by_contra hlen
    obtain ⟨j, _⟩ := h 0 (pos_iff_ne_zero.mpr hlen)
    exact Fin.elim0 j
  · intro hlen i hi
    rw [hlen] at hi
    exact False.elim ((not_lt_of_ge (Arithmetic.zero_le i)) hi)

#print axioms finite_membership_PA
#print axioms finite_membership_model
#print axioms selectedEntry_eval
#print axioms selected_entries_PA
#print axioms selected_entries_model
LEAN
```
