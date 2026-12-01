# Independent spot check · ca06f83

For every infinite c.e. set $A\subseteq\mathbb N$, postcomposition with the inverse enumeration $r:X_A\to X$ is an equivalence of partial-map slices. Postcomposition with the inclusion $j:X_A\hookrightarrow X$ is fully faithful and is an equivalence exactly when $A=\mathbb N$.

Here $X=(\omega,1)$ and $X_A=(\omega,e_A)$, where $e_A$ is the partial identity on $A$. Run a c.e. enumeration of $A$, discard repeats, and let $e(n)$ be the $(n+1)$st distinct output. Infinitude makes $e$ total recursive. The partial recursive search $r(x)=\min\{n:e(n)=x\}$ has domain $A$. Hence $e_Ae=e$, $re_A=r$, $re=1_X$, and $er=e_A=1_{X_A}$. Both arrows are total in the split category since $\bar e=1_X$ and $\bar r=e_A$. For $\mathcal D=\operatorname{Tot}(\operatorname{Split}(\mathrm{Rec}))$, the functors $\Sigma_r:\mathcal D/X_A\to\mathcal D/X$ and $\Sigma_e$ are inverse. They retain the legs of every partial-map span, so they also give inverse functors on the partial-map slices.

The inclusion $j$ is represented by $e_A$. Its monicity lets one cancel $j$ in the equation saying that a span lies over $X$, giving full faithfulness. If $1_X$ were isomorphic to $jp$ for some $p:Y\to X_A$, the underlying isomorphism $b:X\to Y$ would be total because $b^{-1}b=1_X$. The slice equation $jpb=1_X$ would force every natural number to lie in $A$. Thus a proper $A$ excludes the identity family from the essential image, even when $A$ is decidable. For $A=\mathbb N$, $j=1_X$.

Source locations in the frozen manuscript are `04-theory-extensions.tex` lines 244–250 and 274–305, with split totality defined in `02-categorical-preliminaries.tex` lines 104–109.
