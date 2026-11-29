# Sampled question 3. Evaluating an extension at a point

The point selects a fiber of an arbitrary slice extension. Let $t:T\hookrightarrow S$ be essentially incomplete in the base. The factorization of the fixed logical theorem through $t$ supplies $p:1\to T$ with $tp=\lambda$. Pullback along $p$ gives $p^*:\mathcal D/T\to\mathcal D/1\simeq\mathcal D$, and pulling back a constant family recovers its base object.

Suppose the constant family of $t$ had a complete consistent deductively closed extension $W\hookrightarrow T\times S$ in the slice. Its fiber is
\[
 W_p=\langle p\,!_S,1_S\rangle^*W\hookrightarrow S .
\]
Closure follows by pulling back the rule operations, applying initiality to the fiber and restricting to sentences. Pullback preserves the meets and joins used for consistency and completeness. Pulling back the inclusion of the constant family in $W$ gives $t\leq W_p$. Thus $W_p$ would be a complete consistent closed extension of $t$, contradicting its essential incompleteness. The converse implication uses the constant family of a complete consistent base extension and requires no point. A point of $T$ suffices for the stated base-to-slice implication at $t$; the common theorem supplies such a point for every consistent theory.

I read §1.3, p. 7 (lines 192–202 of `sections/01-introduction.tex`) and Theorem 5.3 and its proof, pp. 29–30 (lines 273–282 and 318–351 of `sections/04-theory-extensions.tex`), in the frozen snapshot with manifest digest `7eb3f65275b836f2306ccd97c40a3ba95dc5c49d0bdb94508c09c0e74f7b34ce`. I previously compared the sixth-round change in Theorem 5.3 with its Lean declaration. I filed this derivation before reading any of the Section 1 panel’s answers.
