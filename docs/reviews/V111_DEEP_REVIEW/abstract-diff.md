# Abstract compared with the approved text

The comparison uses the approved `abs_one14` blob named in the arXiv instructions. Each sentence is shown on its own line to make the changes legible. The diff spans intervening revisions of v111. This revision changes the opening and credits Di Paola and Heller’s diagonal construction where it is used in the comparison theorem.

```diff
--- approved abs_one14 (0c4ebd186a209da2746dbc94fb24d6b0081da413)
+++ revised v111 arXiv abstract
@@ -1,11 +1,15 @@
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
+Di Paola and Heller defined recursion categories and sought an algebraization of G\"odel's generalized incompleteness theorem in that setting.
+We give such an algebraization.
+Starting from a recursion category, we construct, under additional hypotheses, internal first-order theories in its restriction idempotent completion.
+Among disjoint pairs $(a,b)$ of restriction idempotents generating consistent theories $T_{a,b}$, exactly the inseparable pairs generate essentially incomplete ones: theories with no complete consistent internal extension in their language.
+A comparison theorem for range functors gives conditions under which Di Paola and Heller's diagonal construction yields an inseparable pair from a Turing morphism.
+We use such pairs to give a categorical form of Smullyan's criterion.
+If a predicate $H$ strongly separates a recursively inseparable pair in a consistent theory and the code of $H(n)$ is computable from $n$, the theorem and refutation codes are recursively inseparable.
+For $(a,b)$ on an object $X$ of propositional atoms, a consistent $T_{a,b}$ with its atom constructor is initial among consistent theories with a sentence assignment on $X$ sending $a$ into theorems and $b$ into refutations.
+Each such assignment extends to a unique translation from $T_{a,b}$.
+The construction is left adjoint to the functor giving theorem and refutation subobjects.
+For inseparable pairs, any consistent theory receiving such a translation is essentially incomplete.
+A theory defines a recursion category over its theorem object.
+Under further hypotheses, a consistent theory is essentially incomplete exactly when its constant family in that category's completion is.
+If PA is consistent, the diagonal pair in Montagna's $S_{\mathrm{PA}}$ generates a consistent, essentially incomplete theory.
+We obtain such theories from uniform computation on binary representations of a Miller sequence and from diagrams of c.e. sets presenting cosheaves on a three-point space.
```
