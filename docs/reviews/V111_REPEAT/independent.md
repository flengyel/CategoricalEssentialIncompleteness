# Independent proof check of three passages in v111

I read the frozen TeX for §§4.2, 5.3 and 8.2 before comparing the arguments with their Lean declarations. The manuscript under review is `0c9ae290` on the `2d925c58` main baseline. The relevant Lean source files matched their Git blobs in tree `4adaeeefb69e11a0ce2e9771f36a52c902b51d3e`.

## Drawn question 1 and Theorem 4.2

The hypothesis is \(1_{FU}=F(1_U)\ne 0_{FU,FU}\). Its use is to infer that the total morphism \(k=\widehat F(\theta g):FU\to\widehat F S\) has nonzero range. If \(\operatorname{ran}(k)=0\), range reception gives \(k=0\), and taking restrictions gives \(1_{FU}=0\). The prior construction of \(g\) and the two zero inverse images do not need this hypothesis. A nonempty split restriction category with restriction zeros must itself have an object with zero identity. Splitting a zero as \(mr=0\), \(rm=1_Z\) gives \(1_Z=r(mr)m=0\). A requirement that every target identity be nonzero would thus exclude this setting. The arithmetic application supplies the relevant nonzero identity at \(F_M\omega\).

`sections/03a-internal-theories.tex` lines 153–206 and `sections/08-essential-incompleteness-of-arithmetic.tex` line 222. In Lean, `V46LogicalComparison.lean` lines 137–165 and 182–230 pass exactly the indicated identity inequality. `V46Comparison.lean` lines 48–70 isolate the range argument.

## Theorem 5.3

Take any consistent complete closed extension \(W\hookrightarrow U\times S\) of \(B_U(u)\) in the slice. Its fiber is the inverse image along \(\langle\lambda_U !_S,1_S\rangle:S\to U\times S\). The parameter may occur in the defining predicate for \(W\). The point \(\lambda_U:1\to U\) is fixed. Evaluating the closed formula subobject \(C(W)\), transporting the rule operations by \(E B\cong 1\), and restricting to sentences gives a closed theory on \(S\). In formulas, the initial derivation algebra gives \(\operatorname{Gen}(W_0)\le W_0\), and axiom introduction gives the other inequality. Pullback preserves consistency, completeness, and the extension inequality. This handles varying \(W\) without assuming that evaluation preserves initial derivation algebras.

`sections/04-theory-extensions.tex` lines 266–275 and 292–339 and `appendices/e-reading-lean-proofs.tex` lines 143–173. `V46AssociatedClosedTheories.lean` lines 36–46 allow every axiom subobject of the constant sentence family. Lines 68–111 evaluate an arbitrary closed \(W\) in the forward implication of `essential_incomplete_iff`.

## Proposition 8.5 and the finite derivations in Theorem 8.6

The input \(e\) indexes the partial computation recognizing the added axioms. A sentence is a nonlogical axiom of \(\Gamma_e\) if its code satisfies the chosen PA axiom predicate or this computation halts. Provability instead asks for a derivation with that conclusion. In the standard model, finitely many added axiom leaves of one derivation have a common stage in any cumulative enumeration: take the maximum of their witness stages, taking stage zero if no such leaves occur. Internal rule consequences do not require witnesses from program \(e\). This supplies a stage for the particular proof’s extra axiom leaves. Section 8.2 uses neither a single stage for the generated theory nor the stage of a sentence’s enumeration as a test for provability. Its fiber statement uses the fixed axiom presentation at the numeral \(e\). Two different presentations with equal standard extensions need not be identified in PA. Section 8.3 subsequently tests for proofs of either sign with the generated provability predicate.

`sections/08a-uniform-theories.tex` lines 19–36, 95–118, 126–142 and 320–343 and `sections/08b-uniform-independent-sentences.tex` lines 102–109. `V46ArithmeticIndexedAxioms.lean` lines 36–43 give the two axiom predicates. `V46ArithmeticIndexedProvability.lean` lines 38–45 and 60–67 give the image of the proof conclusion. `V46ArithmeticIndexedProvabilityFibers.lean` lines 168–179 give the PA-provable comparison at each standard numeral.

## Numerical coordinates and the transport in Lemma 6.8

The infinite c.e. carrier example in §5.3 recovers the input by decoding the first coordinate of a pair. In `V46EnumerableCarrierEnumeration.lean` lines 54–56 and 85–95 the enumeration is given by `(D.enumerate n).unpair.1`. Defining \(p(\langle x,s\rangle)=x\) gives the same map under both conventions for numbering projections.

In Lemma 6.8 the root program computes a conclusion in \(F'\), since its graph represents \(i^{-1}q_nj_n\). Its class gives \(c':P\to F'\), and the transported conclusion is \(i c':P\to F\). For \(F'=\{0\}\) and \(F=\{1\}\), a nullary rule with conclusion \(i(0)=1\) makes the raw root program return \(0\). The codomain comparison is therefore needed. `V46SyntacticDerivationSuccessTransport.lean` lines 104–107 postcompose exactly this comparison. Separately, the nullary product is the singleton predicate \(z=0\), whose unique code \(0\) represents the empty tuple. `V46SyntacticDerivationRules.lean` lines 169–185 derive the simultaneous conditions on the label and the empty tuple. Both clarifications preserve the initiality theorem and its applications.

## Verification

`leanchecker` replayed the following modules.

- `V46LogicalComparison`, `V46AssociatedClosedTheories`, `V46ArithmeticIndexedFibersInference` and `V46ArithmeticIndexedFibersAlgebraSplit`.
- `V46EnumerableCarrierEnumeration`, `V46SyntacticDerivationTotal`, `V46SyntacticDerivationSuccessTransport`, `V46SyntacticDerivationRules` and `V46SignedFirstOrderAdjunction`.

The last module checks the signed first-order adjunction in §4.6. Eighteen named declarations used only `propext`, `Classical.choice` and `Quot.sound`, with `range_witness_of_empty_preimages` using only `propext`. A separate Lean input with warnings treated as errors checked the split-zero identity and the common stage for a finite list of axiom leaves. The indexed-fiber module replays cover the rule base-change and product-initiality components of Proposition 8.5. I compared the exact arithmetic axiom, sentence-image and numeral-comparison declarations by reading their source. The scope is the passages named above.

## Replaying the focused checks

The [receipt](independent-receipt.json) identifies the tested source blobs, nine module names, eighteen declarations, and two independent cases. The three kernel outputs correspond to the two groups above and the free first-order adjunction. [First replay](evidence/independent-kernel.log) · [Second replay](evidence/independent-second-kernel.log) · [Adjunction replay](evidence/independent-adjunction-kernel.log) · [Build log](evidence/independent-combined-build.log.gz)

From a checkout with the pinned toolchain, the following Bash commands rebuild the named modules, replay each compiled object, and check the two attached Lean inputs.

```bash
set -e
repo_root=$(git rev-parse --show-toplevel)
review="$repo_root/docs/reviews/V111_REPEAT"
cd "$repo_root/Lean"
mapfile -t modules < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["replayed_with_leanchecker_exit_0"], sep="\n")' "$review/independent-receipt.json")
test "${#modules[@]}" -eq 9
lake build "${modules[@]/#/+}"
for module in "${modules[@]}"; do lake env leanchecker -v "$module"; done
replay=$(mktemp -d)
cp "$review/evidence/independent-declarations.lean.txt" "$replay/Declarations.lean"
cp "$review/evidence/IndependentProbes.lean.txt" "$replay/IndependentProbes.lean"
lake env lean -DwarningAsError=true "$replay/Declarations.lean"
lake env lean -DwarningAsError=true "$replay/IndependentProbes.lean"
```

[Declaration input](evidence/independent-declarations.lean.txt) · [Axiom output](evidence/independent-declarations.log) · [Independent cases](evidence/IndependentProbes.lean.txt) · [Case output](evidence/independent-probes.log)
