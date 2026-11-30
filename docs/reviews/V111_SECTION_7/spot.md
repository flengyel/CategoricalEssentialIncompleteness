# Independent check of Question 8 — Lemma 7.8

**Pass.** The comparison is a natural isomorphism on all objects of \(\mathcal B_{\mathrm{PA}}\) and all total split morphisms. Its components are independent of the predicate presentations, including when a standard carrier is empty.

Frozen base `2f17b36c28997b29f8bc5eee1b464073e32d3235`
Manifest `f58449e4489bd1b1045d76026d52fb60793c66ade8ecea9feac83423594fe2b1`

Write \(J=J_{\mathrm{PA}}\), \(H=\operatorname{Ult}_{\mathcal U}\mathcal G_{\mathbb N}\), and \(L=\mathcal G_M\), where \(M=\mathbb N^I/\mathcal U\). On a predicate \(C\), the map \(q_C:HJ(C)\to LJ(C)\) takes the class of a \(C(\mathbb N)\)-valued family to its class in \(M\). Equality of two such families is tested on the same set of indices in both quotients, proving injectivity. By Łoś’s theorem, \([a_i]\in C(M)\) exactly when \(E=\{i:\mathbb N\models C(a_i)\}\in\mathcal U\). In that event properness gives \(j\in E\), so replacing \(a_i\) by \(a_j\) outside \(E\) gives a preimage. If \(C(\mathbb N)=\varnothing\), every such \(E\) is empty, hence \(C(M)=\varnothing\). Also \(\varnothing^I=\varnothing\) since \(I\ne\varnothing\). The resulting empty function is a bijection.

For a predicate arrow \(g:C\to D\) with arithmetic graph \(R\), take \(c_i\in C(\mathbb N)\) and put \(d_i=g_{\mathbb N}(c_i)\). Łoś transfers \(R(c_i,d_i)\), true at every index, to \(R([c_i],[d_i])\) in \(M\). The graph is functional in \(M\models\mathrm{PA}\). This proves \(L(Jg)q_C=q_DH(Jg)\), also valid for the empty domain. PA-provable equivalence of representatives gives the same interpreted graph in both models.

For a total split arrow \(f:B\to B'\), present its endpoints by isomorphisms \(u:JC\to B\) and \(v:JD\to B'\). Section 6 gives these presentations and the arrow \(g:C\to D\) with \(Jg=v^{-1}fu\). Set \(\eta_B^u=L(u)q_CH(u^{-1})\), a composite of bijections. The typed naturality calculation is

\[
\begin{aligned}
L(f)\eta_B^u
 &=L(v)L(Jg)q_CH(u^{-1})\\
 &=L(v)q_DH(Jg)H(u^{-1})\\
 &=\eta_{B'}^v H(f)
 \quad:\quad H(B)\longrightarrow L(B').
\end{aligned}
\]

Take \(B'=B\) and \(f=1_B\), allowing \(u\) and \(v\) to be arbitrary presentations of that same object. The equation gives \(\eta_B^u=\eta_B^v\). Taking \(u=1_{JC}\) recovers the specified predicate component. If \(\mathcal G_{\mathbb N}B\) is empty, its presentation gives \(C(\mathbb N)=\varnothing\), so the same argument gives \(\mathcal G_M B=\varnothing\).

The source passages are `sections/05a-internal-syntax.tex` lines 11–33 and 84–111 for predicate graphs and the equivalence, and `sections/06-interpretation-in-models.tex` lines 126–146, 346–363, and 399–453 for the interpretations, ultrapower, and comparison.
