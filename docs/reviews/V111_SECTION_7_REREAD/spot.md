# Independent check of question 5

**Yes.** Lemma 7.5 covers every admissible quantified substitution. The standard model supplies the finite syntax codes. The arbitrary nonempty structure $K$ supplies the values of terms and the truth of formulas.

For $\phi=\forall y\,\psi$, put $a=\llbracket t\rrbracket^K_\sigma$. The successful branches of the Section 6 traversal give the following exhaustive cases.

1. If $y=x$, the result is the original formula, even when substitution in the body would fail. Quantifying over $b\in|K|$ overwrites the update to $x$ on the right, since $\sigma[x\mapsto a][x\mapsto b]=\sigma[x\mapsto b]$.
2. If $y\ne x$ and $x\notin\mathrm{FV}(\psi)$, the absent-variable equation makes the body substitution admissible and returns $\psi$, including when $y$ occurs in $t$. The two assignments agree on all free variables of the quantified formula.
3. If $y\ne x$ and $x\in\mathrm{FV}(\psi)$, success requires an admissible body and $y\notin\mathrm{FV}(t)$. At each $b\in|K|$, the value of $t$ at $\sigma[y\mapsto b]$ remains $a$. The body induction hypothesis applies there, and $\sigma[y\mapsto b][x\mapsto a]=\sigma[x\mapsto a][y\mapsto b]$. Universal quantification gives the claimed equivalence.

For a capture check, substitute $y$ for $x$ in $\forall y\,(x=y)$ with distinct names. The body admits the substitution, but the binder rejects it because $x$ is free in the body and $y$ is free in the replacement. The erroneous captured result $\forall y\,(y=y)$ would be true in every two-element structure, while the original formula after updating $x$ to $\sigma(y)$ is false there.

The product comparison and $\mathcal G_{\mathbb N}(i_{\mathrm{Adm}})$ give the injection $m_{\mathrm{Adm}}:\mathcal G_{\mathbb N}\mathrm{Adm}\hookrightarrow\mathcal G_{\mathbb N}\mathrm{Fm}\times\mathbb N\times\mathcal G_{\mathbb N}\mathrm{Tm}$. For a successful triple $(\ulcorner\phi\urcorner,x,\ulcorner t\urcorner)$, its unique preimage $u$ is the input to $\mathcal G_{\mathbb N}(a_F):\mathcal G_{\mathbb N}\mathrm{Adm}\to\mathcal G_{\mathbb N}\mathrm{Fm}$. Its output is $\ulcorner\phi[x:=t]\urcorner$. The semantic equivalence uses assignments $\mathbb N\to |K|$ on both sides.

The source passages are Section 7, lines 221–258 and 261–296, Section 6, lines 547–562 and 590–605, and Appendix A, lines 398–425, 440–455, and 468–490.
