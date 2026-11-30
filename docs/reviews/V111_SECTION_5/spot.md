# Independent spot check · Question 6

Yes. In Theorem 5.3, pullback along `!_U: U → 1` carries every deductively closed sentence theory to a deductively closed constant family. The forward implication requires no point of `U`.

Write $B=!_U^*$, and let $v\hookrightarrow S$ be closed. The initial derivation algebra for axioms $v$ has conclusion map $c_v:D_v\to\Phi$. Its regular image $C(v)\hookrightarrow\Phi$ admits the rule operations, and pulling the image back along $j:S\hookrightarrow\Phi$ gives the image of the sentence conclusions. Closedness and axiom introduction therefore give $j^*C(v)=v$.

For each rule with $n$ premises, its domain of application to $C(v)$ is $R_n\times_{\Phi^n}C(v)^n$. Pullback preserves this finite-limit construction and the finite coproduct of the rule domains. Thus the operations on $C(v)$ pull back to the operations on $BC(v)$ for the parameterized logical rules. In arity zero the logical axiom schemes and the chosen sentence axioms are separate summands: $B(L+v)\cong BL+Bv$, with the second summand included by the pullback of axiom introduction. This uses the stipulated constant logical rules and the particular axiom family $Bv$. The slice initial algebra for $Bv$ consequently maps over $B\Phi$ to $BC(v)$. Taking the image of sentence conclusions gives
\[
\operatorname{Gen}(Bv)\le (Bj)^*BC(v)=B(j^*C(v))=Bv.
\]
Axiom introduction gives the opposite inclusion. The argument requires only the existence of the slice initial algebra.

If $v\ge u$ is also consistent and complete, $Bv\ge Bu$. The refutation subobject pulls back to $(B\nu)^*Bv=B(\nu^*v)$. Finite-limit preservation gives the meet, and stability of the initial object preserves bottom. Hence consistency is preserved. Joins are images of copairings, so pullback-stable regular images and finite coproducts preserve the join, and $B$ preserves top. Hence $Bv$ is complete. Such an extension would contradict essential incompleteness of $Bu$, proving the forward implication for the given consistent $u$. A point enters only in passage from a possibly nonconstant slice extension to its fiber in the converse.

Source locations in the frozen manuscript: §4, `03a-internal-theories.tex` lines 20–30 and 39–59; Appendix A, `a-syntax-and-theories.tex` lines 499–535, 543–572, 623–661, and 724–741; §5, `04-theory-extensions.tex` lines 121–134 and 271–319.
