# Section 4 spot check — generation and composition

For a logical translation \(\sigma:P\to Q\), inverse image along its sentence map takes closed theories to closed theories. Indeed, the pullback along \(\sigma_\Phi\) of the least rule-closed formula subobject generating a closed \(Q\)-theory \(U\) is rule-closed, by the rule-instance maps. Its sentence part is \(\sigma^*U\), so leastness and extensivity give \(\operatorname{Gen}_P(\sigma^*U)=\sigma^*U\).

Let \(A\hookrightarrow S_P\) be any axiom subobject. For every closed \(Q\)-theory \(U\), the reflection into theories, the image–inverse-image adjunction, and the translation adjunction give

\[
\operatorname{Gen}_Q(\sigma_! A)\le U
\iff A\le\sigma^*U
\iff\operatorname{Gen}_P(A)\le\sigma^*U
\iff\sigma_\#\operatorname{Gen}_P(A)\le U.
\]

The outer objects are closed and have the same upper bounds among theories, so they are equal. For composable \(P\xrightarrow{\sigma}Q\xrightarrow{\rho}R\), pullback gives \((\rho\sigma)^*=\sigma^*\rho^*\) on subobject classes, hence on theories. Its left adjoint is both \((\rho\sigma)_\#\) and \(\rho_\#\sigma_\#\). Poset antisymmetry gives equality. Equivalently, the closure identity applied to the raw image \(\sigma_!T\) removes the intermediate generation, giving \(\rho_\#\sigma_\#T=\operatorname{Gen}_R(\rho_!\sigma_!T)\) for each closed \(P\)-theory \(T\).

No defect found in these claims. Frozen source: `sections/03b-internal-adjunctions.tex`, lines 27–63 and 138–186.
