# Optional change to one sentence of the abstract

The suggested-edits patch preserves the entire published abstract. The two writing referees also proposed naming the object assignment of the left adjoint. This optional wording retains consistency, inseparability, the historical aim, and the construction from a recursion category. The sole change from the current abstract is as follows.

> These initial theories assemble into a left adjoint to the functor taking a theory to its theorem and refutation subobjects.

Proposed wording

> The functor assigning the generated theory to each such pair is left adjoint to the functor taking a consistent theory to its theorem and refutation subobjects.

The full comparison with the designated abstract `abs_one14` follows. The earlier differences are already in the frozen edition.

```diff
--- approved abs_one14 (0c4ebd186a209da2746dbc94fb24d6b0081da413)
+++ optional v111 abstract, shown by sentence
@@ -1,11 +1,11 @@
-From a recursion category we construct, under additional hypotheses, internal first-order theories in its restriction idempotent completion.
-Among disjoint pairs of restriction idempotents generating consistent theories, exactly the inseparable pairs generate essentially incomplete ones: theories with no complete consistent internal extension in their language.
-Di Paola and Heller proved diagonal domains inseparable toward an algebraization of incompleteness that never appeared.
-A comparison theorem for range functors gives conditions for diagonal pairs of Turing morphisms to be inseparable; we apply such pairs to theories for a categorical form of Smullyan's criterion: a consistent theory strongly separating a recursively inseparable pair has recursively inseparable theorems and refutations.
-Disjoint $a,b$ on an object of nullary predicates give two families of atoms; the least theory proving the first and refuting the second is $T_{a,b}$.
-The construction is left adjoint to the functor giving theorem and refutation subobjects, so translations from $T_{a,b}$ into $T$ correspond to assignments of sentences of $T$ sending $a$ into theorems and $b$ into refutations.
-When $a,b$ are inseparable, every consistent theory receiving such a translation is essentially incomplete.
-Each theory determines a recursion category over its theorem object; under further hypotheses, the theory is essentially incomplete exactly when its copy in the completion is.
-Theory extensions induce fully faithful functors between these completions, adjoint on both sides to pullback.
-We apply this criterion in three recursion categories: Montagna's $S_{\mathrm{PA}}$ (for consistent PA), uniform computations on all binary representations of a Miller sequence, and one built from diagrams of c.e. sets presenting cosheaves on a three-point space.
-In each we prove an internal theory consistent and essentially incomplete.
+In their 1987 paper Dominical categories: recursion theory without elements, Robert A.
+Di Paola and Alex Heller introduced recursion categories as the setting for an algebraization of generalized incompleteness.
+They reserved the algebraization for subsequent work.
+This monograph aims to realize their objective.
+Instead of representing computable functions in a given theory, we begin with a recursion category and construct, under additional hypotheses, first-order theories internal to its restriction idempotent completion.
+Suppose the subobjects represented by a disjoint pair of restriction idempotents generate a consistent theory.
+That theory is essentially incomplete, meaning that it has no complete consistent internal extension in its language, exactly when the pair is inseparable.
+It is also initial among consistent theories with an assignment of sentences that are provable on the first subobject and refutable on the second.
+The functor assigning the generated theory to each such pair is left adjoint to the functor taking a consistent theory to its theorem and refutation subobjects.
+For each of three recursion categories, we construct a consistent, essentially incomplete theory internal to its restriction idempotent completion.
+The examples use Montagna's syntactic category for Peano arithmetic (assuming that Peano arithmetic is consistent), uniform oracle computation from all binary representations of a fixed Miller sequence, and cosheaves on a three-point space.
```
