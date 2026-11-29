# High-level abstract compared with the approved text

The comparison uses the approved `abs_one14` blob named in the arXiv instructions. Line breaks separate sentences for the diff. The revised abstract states the Di Paola–Heller problem, the reversal of order, the adjunction, the incompleteness criterion and the three applications.

```diff
--- approved abs_one14 (0c4ebd186a209da2746dbc94fb24d6b0081da413)
+++ revised v111 arXiv abstract
@@ -1,11 +1,9 @@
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
+Di Paola and Heller gave an element-free algebraic formulation of recursion theory and sought an algebraization of G\"odel's generalized incompleteness theorem in the recursion categories they defined.
+We provide such an algebraization.
+The usual approach represents computable functions in a given formal theory.
+We reverse this order and begin with a recursion category, where Di Paola and Heller's diagonal construction can produce an inseparable pair of restriction idempotents from a Turing morphism.
+A disjoint pair on one object specifies which propositional atoms to assert and which to refute.
+Under additional hypotheses these axioms generate a first-order theory in the restriction idempotent completion.
+On pairs generating consistent theories, this construction is left adjoint to the functor assigning to each consistent theory its subobjects of provable and refutable sentences.
+A consistent theory so generated is essentially incomplete (has no complete consistent internal extension in its language) exactly when its pair is inseparable.
+The applications concern Montagna's syntactic category for Peano arithmetic (assuming its consistency), uniform computation from all binary representations of a Miller sequence, and diagrams of computably enumerable sets presenting cosheaves on a three-point space.
```
