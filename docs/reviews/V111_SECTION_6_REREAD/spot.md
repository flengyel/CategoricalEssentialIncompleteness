# Question 8 · Theorem 6.9

Theorem 6.9 gives the three rules by reference to Appendix A, and its image claim is correct. The proof’s local description at `05a-internal-syntax.tex` lines 760–764 omits the chosen axiom inclusion and the structural maps when it calls all the arrows composites of constructors and substitution morphisms. The appendix explicitly supplies them.

Write \(F=\mathrm{Fm}\) and \(j:S\hookrightarrow F\) for the sentence inclusion. For the given \(i_A:A\hookrightarrow S\), the complete data are as follows (`a-syntax-and-theories.tex`, lines 607–637).

| Arity | Rule object | Ordered premises | Conclusion |
|---|---|---|---|
| 0 | \(L+A\) | The unique arrow \(!:L+A\to 1=F^0\) | \([\lambda,j\circ i_A]:L+A\to F\), where \(\lambda\) copairs the seven logical axiom schemes |
| 1 | \(V\times F\) | \(\pi_F:(x,\varphi)\mapsto\varphi\) | \((x,\varphi)\mapsto\forall x\,\varphi\) |
| 2 | \(F^2\) | \(\langle\pi_1,\Rightarrow\rangle:(\varphi,\psi)\mapsto(\varphi,\varphi\Rightarrow\psi)\) | \(\pi_2:(\varphi,\psi)\mapsto\psi\) |

In particular, the nonlogical branch lands in \(F\) through the *chosen* mono \(i_A\). Lemma 6.8 applies to precisely these data with \(N=2\). The regular image of \(c_A:D_A\to F\) is the least formula subobject containing both axiom branches and closed under generalization and modus ponens. Stability of regular images under pullback identifies its sentence part with \(\operatorname{im}(c_{A,S})=S\times_F\operatorname{im}(c_A)\), the least sentence theory containing \(A\). Its numerical predicate is \(\operatorname{Sent}(z)\land\exists p\,G_{e_A}(p,z)\) (`05a-internal-syntax.tex`, lines 730–747, 765–784; `a-syntax-and-theories.tex`, lines 639–663). Spelling out the maps locally would correct the proof’s description without changing the theorem.
