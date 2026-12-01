# Which principal-upset morphisms give the two maps of a cosheaf on the three-point space?

The two maps are $C(\uparrow c\hookrightarrow\uparrow a)$ and $C(\uparrow c\hookrightarrow\uparrow b)$. With $x\le y$ meaning that every open containing $x$ contains $y$, the strict point relations are $a<c$ and $b<c$. The principal upsets are $\uparrow c=\{c\}=O_0$, $\uparrow a=\{a,c\}=O_1$, and $\uparrow b=\{b,c\}=O_2$. Passing from a point to its principal upset reverses the order. Covariance on open inclusions therefore gives $C(O_1)\leftarrow C(O_0)\to C(O_2)$.

The printed construction is correct. The cover $X=O_1\cup O_2$ has intersection $O_0$, so the canonical map $C(O_1)\amalg_{C(O_0)}C(O_2)\to C(X)$ is a bijection. For a computably enumerable diagram, this pushout is taken in $\mathbf{Set}$ after passing to the underlying sets.

Checked against v111 at `1ab9d22`, §10, p. 73 (`sections/09-three-point-space.tex`, lines 15–44, 67–70), and Proposition B.1, p. 94 (`appendices/b-three-point-cosheaves.tex`, lines 5–42).
