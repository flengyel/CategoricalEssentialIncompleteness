# Section 4 independent spot check

The free theory on the theorem and refutation subobjects of a consistent theory \((P,T)\) is consistent because it is contained in the inverse image of \(T\) under the translation that interprets each new atom as the sentence naming it. This same translation is the counit.

Put \(X=S_P\), \(R=\nu_P^*T\), and \(F=T_{T,R}\hookrightarrow S_X\). Initiality of the free syntax extends \(1_{S_P}\) to a logical translation \(\epsilon:P_X\to P\). Its sentence component \(e:S_X\to S_P\) satisfies \(e\theta_X=1_{S_P}\) and \(e\nu_X=\nu_Pe\). The translation Galois connection makes \(U=e^*T\) a closed sentence theory. Pullback preserves meets and, by pullback stability of the initial subobject, bottom. Hence

\[
 U\wedge\nu_X^*U=e^*(T\wedge\nu_P^*T)=e^*\bot=\bot.
\]

Both sets of signed generators lie in \(U\). Indeed, \(\theta_X^*U=T\) and \((\nu_X\theta_X)^*U=R\). Leastness of generation gives \(F\le U\), whence \(F\wedge\nu_X^*F\le U\wedge\nu_X^*U=\bot\). This verifies the extra object condition on \(J_{\mathrm{FO}}(P,T)=(S_P,T,R)\) in \(\mathsf{Pair}_c\). Disjointness of \(T\) and \(R\) is the other condition and follows directly from consistency of \(T\).

The inequality \(F\le e^*T\) makes \(\epsilon\) a theory morphism \((P_{S_P},F)=\Sigma_{\mathrm{FO}}J_{\mathrm{FO}}(P,T)\to(P,T)\). Its restriction to atom names is the identity of \(J_{\mathrm{FO}}(P,T)\), so the hom-set bijection identifies it as the counit. The atom inclusion \(\theta_X:X\to S_X\) underlies the unit at the pair. For a concrete type check in ordinary syntax, the atom named by \(\neg s\) and the negation of the atom named by \(s\) have different outer constructors in \(P_{S_P}\). Evaluation \(e\) sends both to \(\neg s\). Thus the identity on names extends to a sentence map that can identify distinct free sentences.

Frozen source `7bac3acb581f94ad80756fd722261336fd1f60c5`, under `manuscript/latex/sections/`. The consistency definition is in `03a-internal-theories.tex`, lines 41–45. In `03b-internal-adjunctions.tex`, lines 27–40 give leastness of generation, lines 138–151 give inverse-image closure, lines 391–416 define the signed theory and the categories, lines 439–453 identify the two adjunction maps, and lines 508–527 prove the containment and consistency.
