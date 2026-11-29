# Sampled question 1. Generation and composition in Theorem 4.5

The reverse inequality follows from $A\leq\operatorname{Gen}_P(A)$ by monotonicity of $\operatorname{Gen}_Q\sigma_!$. For composition, apply the generation identity for the **second** translation $\rho$ to the ordinary sentence subobject $\sigma_!U$.

Let $\sigma:P\to Q$ be a logical translation and $A\hookrightarrow S_P$ a sentence subobject. Ordinary direct image $\sigma_!$ maps subobjects of $S_P$ to subobjects of $S_Q$. Generation $\operatorname{Gen}_Q$ takes the latter to $Q$-theories. On a $P$-theory $U$, the generated direct image is $\sigma_\# U=\operatorname{Gen}_Q(\sigma_!U)$, using its underlying sentence subobject in $\sigma_!U$.

For the first inclusion, put $T=\operatorname{Gen}_Q(\sigma_!A)$. Since $\sigma_!A\leq T$, the image–inverse image adjunction gives $A\leq\sigma^*T$. Inverse image of a theory is a theory, so $\operatorname{Gen}_P(A)\leq\sigma^*T$. Transposing and then applying generation gives
\[
 \sigma_\#\operatorname{Gen}_P(A)\leq\operatorname{Gen}_Q(T)=T.
\]
For the converse apply $\operatorname{Gen}_Q\sigma_!$ to $A\leq\operatorname{Gen}_P(A)$. This yields $T\leq\sigma_\#\operatorname{Gen}_P(A)$.

For $\rho:Q\to R$, the equality just proved at $B=\sigma_!U\hookrightarrow S_Q$ says $\rho_\#\operatorname{Gen}_Q(B)=\operatorname{Gen}_R(\rho_!B)$. Thus
\[
 \rho_\#\sigma_\# U
 =\operatorname{Gen}_R(\rho_!\sigma_!U)
 =\operatorname{Gen}_R((\rho\sigma)_!U)
 =(\rho\sigma)_\# U .
\]
The second equality uses composition of ordinary images along the sentence morphisms. [Theorem and proof, p. 21](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/cei-manuscript-v111-language5-20261129/manuscript/latex/sections/03b-internal-adjunctions.tex#L132-L180)

I previously prepared the formalization correspondence for this edition, including its paragraph on Theorem 4.5. I derived this answer from the frozen manuscript before reading any sixth-round referee filings. The snapshot manifest digest is `59124972a50e4796544abd411b439c1b2b39309aed02da94a083405eeb9b06a5`.
