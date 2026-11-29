# Lean verification of the v109 comparison theorems

Lean checked Theorem 3.1, Corollaries 3.2–3.3 and Theorem 4.2 at the source hashes below. The comparisons compile without an assumption that inverse image preserves binary joins. The three general range lemmas use only `propext`. The same run checked the represented-subobject correspondence of §2.1, including its criterion for exhaustiveness at a fixed target.

## Tested sources

The test used the [v108 source at `496aa305`](https://github.com/flengyel/CategoricalEssentialIncompleteness/tree/496aa305df87bb9a126f9769f6c9e7613fa5d1f7/Lean) with the four comparison files below replaced by their v109 sources. The intervening [review commit `e79795ce`](https://github.com/flengyel/CategoricalEssentialIncompleteness/commit/e79795cebdacd1da3ad0bd881490934b74262dc0) changed only review material. Each file in the table is under `Lean/CategoricalEssentialIncompleteness/`.

| Lean source | SHA-256 |
|---|---|
| `V46Comparison.lean` | `064ef737266d9ff68e55fc1e99373f2dbee2e4128602719fa926b760373572fc` |
| `V46ComparisonChecks.lean` | `c5bcc433b3ac63e0c1d5cb6737dab0a1c1b5adb497c48277c192ad7eb9e5afa4` |
| `V46LogicalComparison.lean` | `899be03551c19d7e78ec088e614fbb9e28fbf83e3c2126326ba728af54f54ac6` |
| `V46LogicalChecks.lean` | `5cab557e19c746a3e542ba036d7cd8958ee1647f889debb33345f87cefe907c8` |
| `V46RepresentedSubobjects.lean` | `1028728dd8355c39dbaaceed04b08a0348b0a760b90014dd7ba51cfc602f26d4` |
| `V46RepresentedSubobjectsChecks.lean` | `2490265580618bc4963b4f89d198bb2fa59d7393f29784b90aa386347f5c6131` |

The compiler was `leanprover/lean4:v4.35.0-rc2`, commit `11acb17ec6b07a8f9e9173e6845197929540936b`, on x86-64 Linux. All 16 dependencies were checked out at their `lake-manifest.json` revisions. The direct dependency pins were Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55` and Foundation `01f617fbe240a84aaf1c45b31b9d65e0a2e21c1d`. The [Lake manifest](../Lean/lake-manifest.json) had SHA-256 `dd5f7f867d71fe154419da53bf44efc1b981c7f395ad2eb899bca923d27626a3`.

## Build and kernel replay

From `Lean/`, the following build completed all 1,242 Lake jobs, including cached dependencies. The comparison and represented-subobject modules compiled from source. Five linter warnings came from the pre-existing dependency `RestrictionSpans.lean`. Each of the six `leanchecker` invocations exited zero after replaying that module’s declarations against its imports.

```sh
lake build +CategoricalEssentialIncompleteness.V46ComparisonChecks \
  +CategoricalEssentialIncompleteness.V46LogicalChecks \
  +CategoricalEssentialIncompleteness.V46RepresentedSubobjectsChecks

export LEAN_NUM_THREADS=1
for m in V46Comparison V46ComparisonChecks V46LogicalComparison V46LogicalChecks \
    V46RepresentedSubobjects V46RepresentedSubobjectsChecks; do
  lake env leanchecker -v CategoricalEssentialIncompleteness."$m" || exit 1
done
```

## Axioms

The following check exited zero. The first three declarations used only `propext`. `source_noncoverage_of_interpretation` used `propext` and `Classical.choice`. Each of the other nine used `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake env lean --memory=4096 -DwarningAsError=true --stdin <<'LEAN'
import CategoricalEssentialIncompleteness.V46ComparisonChecks
import CategoricalEssentialIncompleteness.V46LogicalChecks
import CategoricalEssentialIncompleteness.V46RepresentedSubobjectsChecks
open CategoricalEssentialIncompleteness.LocalConnectedness
#print axioms range_inf_sup_of_empty_preimages
#print axioms range_witness_of_empty_preimages
#print axioms noncoverage_of_empty_preimages
#print axioms comparison_zero_inverse_images
#print axioms comparison_range_witness
#print axioms no_lifted_complementary_separator
#print axioms source_inseparable_of_complementary_conditionals
#print axioms source_noncoverage_of_interpretation
#print axioms logical_comparison_target
#print axioms logical_comparison
open CategoricalEssentialIncompleteness.V46.RestrictionSubobjects
#print axioms representedOrderIso
#print axioms representedOrderIso_of_splitting
#print axioms representedOrderIso_surjective_iff
LEAN
```
