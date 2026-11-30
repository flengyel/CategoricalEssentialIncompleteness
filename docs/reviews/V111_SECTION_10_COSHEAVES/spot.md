# Independent fourth reading, Corollary 10.9

For each consistent internal sentence theory \(u:U\hookrightarrow S_{\mathrm f}\) extending \(t:T_{\mathrm f}\hookrightarrow S_{\mathrm f}\), the required total morphism in \(\mathcal E=\mathrm{Tot}(\mathcal A)\) is

\[
j=\langle\lambda_U\circ !_{S_{\mathrm f}},1_{S_{\mathrm f}}\rangle:S_{\mathrm f}\longrightarrow U\times S_{\mathrm f}.
\]

Here \(!_{S_{\mathrm f}}:S_{\mathrm f}\to1\), and \(\lambda_U:1\to U\) is the factor of the global logical theorem \(\mathrm{in}_{\mathrm p}(p_*\Rightarrow p_*):1\to S_{\mathrm f}\) through \(u\). The global atom \(p_*\) comes from the compatible zero tuples at the three vertices. Thus \(u\lambda_U=\mathrm{in}_{\mathrm p}(\top)\). On the sentence family \(\pi_1:U\times S_{\mathrm f}\to U\), taking inverse image along \(j\) computes the fiber at \(\lambda_U\), with \(1\times_U(U\times S_{\mathrm f})\cong S_{\mathrm f}\). These are ordinary pullbacks in \(\mathcal E\).

Write \(v=\nu_{\mathrm f}^*u:R\hookrightarrow S_{\mathrm f}\). The two slice subobjects are \(1_U\times u:U\times U\hookrightarrow U\times S_{\mathrm f}\) and \(1_U\times v:U\times R\hookrightarrow U\times S_{\mathrm f}\), both over \(U\) by first projections. They are respectively \(\pi_2^*u\) and \(\pi_2^*v\). Since \(\pi_2j=1_{S_{\mathrm f}}\), their inverse images are \(j^*(1_U\times u)=u\) and \(j^*(1_U\times v)=v=\nu_{\mathrm f}^*u\), as subobjects.

If complementary slice subobjects \(C,D\) contain these two subobjects respectively, \(j^*C,j^*D\) contain \(u,v\) respectively. Their coproduct decomposition remains disjoint and exhaustive under pullback by extensivity of \(\mathcal E\). Thus \(j^*C,j^*D\) would be a complementary separator in \(\mathcal A\), contradicting the base inseparability from the signed axioms and the domain-incompleteness corollary. The reasoning allows the separator to vary with the parameter. It proves the slice inseparability for every specified consistent extension, including \(u=t\). The separate claim of essential incompleteness for the constant family uses the associated-incompleteness theorem and the same point of \(U\). The properness condition on \(n:T_{\mathrm f}\hookrightarrow U\) concerns only essential surjectivity of the comparison functor.

Source locations in frozen v111 (`a1b4da1`): `09-three-point-space.tex` lines 673–676, 739–744, 766–810; `04-theory-extensions.tex` lines 261–273, 290–321, 361–383; `03a-internal-theories.tex` lines 226–250.
