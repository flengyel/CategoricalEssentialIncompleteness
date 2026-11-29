# Supplementary reader’s dispositions

Manuscript v111, `cb3bd9ed4642ed1995894284f02730d7e486d4da`.

**M/C3 and W on S4. Accepted.** Appendix B.4 defines $G_j$ on the whole numerical product $\mathbb N^{m(Y_j)}\times\mathbb N^{d_j}$, with domain $D_j$, by waiting until the input appears in an enumeration of $D_j$ (lines 429–437). The index $s_j(y)$ exists for every $y\in\mathbb N^{m(Y_j)}$. Its encoded input is $\operatorname{encode}_{d_j}x$, so the tuple $x$ ranges over $\mathbb N^{d_j}$ even when $y\notin|Y_j|$. In the latter case the wait diverges for every $x$ since $D_j\subseteq |Y_j|\times V_j$. Restricting the proposed clarification to the carrier $|Y_j|$ would omit this consequence.

In (35), keep the equality with the categorical component $F_j(y,x)$ and give it the qualifier “$(y\in |Y_j|)$” in place of “with domain $D_j$”. Immediately after the display, write “For every $y\in\mathbb N^{m(Y_j)}$, the computation on the left has domain $\{x\in\mathbb N^{d_j}:(y,x)\in D_j\}$.” This types the variable of the specialized computation, preserves its behavior on the whole ambient product, and does not evaluate the categorical $F_j$ outside its source. The total map $s_j$ and the decoding and encoding in (35) retain their separate types.

**W on S1–3. Accepted.** For Proposition 6.6 use the carrier $\xi:X\to P$ of an algebra in $\mathcal B_T/P$. For Corollary 10.6 use the proposed two sentences naming the algorithm: “Enumerate finite derivations by modus ponens from the c.e. axioms and all instances of the three logical schemes. Their conclusions enumerate $U$.” For Appendix B.1 output pairs of endpoints of the enumerated paths; the already enumerated diagonal covers isolated vertices.
