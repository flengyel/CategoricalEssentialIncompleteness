The common graph of the restricted maps is
\[
R_e(y)\land G_p(y,z)\quad\longleftrightarrow\quad R_e(y)\land G_q(y,z),
\qquad R_e(y)\equiv\exists x\,G_e(x,y).
\]
Here \(f=[e]_T\), \(g_1=[p]_T\), \(g_2=[q]_T\), and \(g_1f=g_2f\). The range idempotent has graph \(R_e(y)\land u=y\), so composition gives the two restricted graphs displayed above.

Reason in \(T\). Given \(G_e(x,y)\) witnessing \(R_e(y)\) and \(G_p(y,z)\), the composite \(g_1f\) has output \(z\) at \(x\). Equality of composite graphs gives \(\exists u\,(G_e(x,u)\land G_q(u,z))\). PA proves functionality of \(G_e\), so \(G_e(x,y)\) and \(G_e(x,u)\) force \(u=y\), yielding \(G_q(y,z)\). Interchanging \(p,q\) proves the converse. The universally closed equivalence gives \(g_1[R_e]_T=g_2[R_e]_T\). Ordinary existential elimination suffices for the preimage witness. Neither a choice of preimages nor a soundness assumption on \(T\) is required.

Source anchor. Frozen commit `4927bcd26a0b4dfc5f01eb755056c8076729a177`, Section 6, `manuscript/latex/sections/05-syntactic-recursion-category.tex`, lines 199–213 (partial identity and range predicate) and 235–250 (range and agreement).
