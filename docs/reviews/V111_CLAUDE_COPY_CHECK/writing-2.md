# Dispositions of Claude’s arithmetic copy check

I checked all 73 items in the original writing-2 filing at snapshot 1f9f5ead1dcc405f578158215d1f02d9629b12ba1c726e86442dbd3079a9e00f, base commit 53366ef, against the successor of manuscript commit 72e6c5c1. The source file cited for each item is the one named in the original filing. The changes cover every finding. Where a proposed replacement had a typing problem or conflicted with another notation, the table gives the form adopted instead.

The section order runs from the arithmetic graph presentation and its total splitting, through syntax, substitution, derivation algebras, interpretation and soundness, to the internal arithmetic theory, indexed theories, uniform independence, numerical realization, numerical incompleteness, numeral instances and the associated categories. I consulted Knuth, Larrabee and Roberts, §1, points 5, 11, 14 and 17 on theorem hypotheses, introducing variables, notation and ambiguity. I checked the changed formulas against their uses in the statements, proofs and corresponding constructions. This filing is an editorial review of these items.

| Finding | Disposition in the revised manuscript |
|---|---|
| F1 | Assigned $a_\Gamma$ to the described witness search and identified the program whose halting runs are considered. |
| F2 | Replaced “its least value” with “the least such $n$”. |
| F3 | Named $G_{a_\Gamma}$ as the graph equivalent to $\Gamma$. |
| F4 | Cited the numbered program-composition identity and identified the program class representing the identity. |
| F5 | Named and typed $J_T:\mathcal P_T\to\mathcal B_T$ where it is constructed. The subsequent use cites that equivalence. |
| F6 | Wrote $e'=\overline{e'}$ so the restriction applies to the entire primed morphism. Numerals are underlined. |
| F7 | Kept $E$ as the explicitly defined equalizer predicate and renamed the immediately following shared cospan codomain $B$. |
| F8 | Used long implication arrows for the two arithmetic implications. |
| F9 | Placed the injectivity display immediately before the deduction of functionality for the transposed relation. Identified $J_T$ as the change of presentation. |
| F10 | Named the implication from the coded witnesses to the entries of the original list, then stated the converse. |
| F11 | Used $\mathsf{Fun}_k,\mathsf{Rel}_k$ for the function- and relation-symbol objects and their carrier predicates. $\Sigma_1$ is the formula class. |
| F12 | The Boolean test takes the pair $(x,y)$ and returns true exactly when $x=y$. |
| F13 | The carriers in the slice are $(X,\xi),(Y,\upsilon)$ and the chosen projection graphs represent $\xi:X\to P,\upsilon:Y\to P$. Naming only $X,Y$ as the slice objects would omit part of their data. |
| F14 | Identified the inputs as the node label, the child values and the fixed parameter. |
| F15 | Assigned the unique constructor decomposition to the input. |
| F16 | Defined $\operatorname{List}_V$ with the section’s defining equivalence sign $\equiv$. |
| F17 | Declared the input $(p,w)$ with $P(p)$ and $\operatorname{List}_V(w)$ before the fiber recursion. |
| F18 | Used $W$ for the list object and cited the appendix’s $K$-algebra on $(W,W)$. |
| F19 | Introduced $a_T,b_F$ as the substitution morphisms of the appendix, then identified them with the morphisms computed by the traversal. Kept the appendix’s names. |
| F20 | Used $K_E$ after declaring $E=V\times\mathrm{Tm}$. |
| F21 | Replaced the bare numerical success test $b$ by $\operatorname{tag}(\varphi,x,t)$, distinct from the substitution morphism $b_F$. |
| F22 | Named $a_T,b_F$ as the graph morphisms being restricted. |
| F23 | Declared $N$ and the objects $F,R_0,\ldots,R_N$ before the family of rule morphisms. |
| F24 | Wrote $F'(z)$ and $C_n(r)$ for the predicates presenting $F'$ and $R'_n$. The rules $p_n,q_n$ are transported along $i,j_n$. Used the same predicates in the recursive test, graph typing and constructor equation. |
| F25 | Used $\operatorname{tuple}_n(z_1,\ldots,z_n)$ for the fixed-length code in both rule-premise displays. |
| F26 | Attributed the constructor equations to the node list and specified that induction is on the tree code. |
| F27 | Identified $B_n(P,c)$ as the indicated summand of $H'(P,c)$ and cited the appendix defining it. |
| F28 | Used $\operatorname{Ev}_a(d,y)$ for a rule-algebra evaluation throughout; $E(e,x,h)$ remains the bounded program evaluator. |
| F29 | Wrote $q(y)=c(d)$, which types both evaluations in the base. |
| F30 | Named $\alpha$ both in the totality assertion and in the slice equation giving $q(y)=q_n(r)=c(d)$. |
| F31 | Defined the sentence predicate by its empty free-variable list and identified the choices of $P(p),e_c$ in the derivation-initiality lemma. Here $F'=F=\mathrm{Fm}$ and $i$ is the identity, so $e_c$ represents the actual conclusion morphism. The general derivation carriers are $D_A,D_{A,S}$ and their arithmetic code predicates are $\mathrm{Prf}_A,\mathrm{Prf}_{A,S}$. |
| F32 | Recalled $R_e$ before using it and identified exactly which input the interpretation sends to $y$. |
| F33 | Parenthesized $F_M([e]_T)$, $F_M(s)$, $F_M(c')$ and $F_M(c)$ in the cited passages and used the declared set $X_M$. |
| F34 | Used $\mathcal G_M$ for the total interpretation functor and $G_e$ for the program graph. Kept the transition from $F_M$ to its extension to splittings and then to its total functor. |
| F35 | Identified the conclusion morphism by theorem reference and the code predicate presenting the source of its pullback to sentences. |
| F36 | Used $m_{\mathrm{Adm}}$ for the injection of the interpreted admissibility object and for its image condition. |
| F37 | Named the rule instance and its premises, distinguished the child derivations and identified the root formula. |
| F38 | Named the set-valued ultrapower functor $\operatorname{Ult}_{\mathcal U}$ in all definitions, compositions and naturality equations. |
| F39 | Used $I_0$ for the set of coordinates under discussion in each of the two distinct ultrapower arguments; $J_T$ retains its functor meaning. |
| F40 | Wrote “the regular image of $\mathcal G_Mc_{A,S}$” in the ultrapower theorem statement and named the inverse image along $\mathcal G_M\nu$. |
| F41 | Identified the solutions as the codes of the sentences in $\Gamma$. |
| F42 | Used $\operatorname{Der}_A(z)$ for the formula-image predicate $\exists p\,G_{e_A}(p,z)$; restriction to sentence codes remains explicit. This differs from the proof-code predicate $\mathrm{Prf}_A(p)$ and the set $\mathrm{Thm}_\Gamma$ of theorem codes. |
| F43 | Specified the computation trace and half the even output as witnesses for the existential quantifiers in the instance of $\alpha$. |
| F44 | Used $\equiv$ to define $C(x)$ and $C'(x)$. |
| F45 | Specified the underlying set $C(M)=\{x\in |M|:M\models C(x)\}$ whose partial identity is denoted by $[C(M)]$. |
| F46 | Named $t_\Gamma$ as the theory being interpreted. |
| F47 | Named the total function $k=F_{\mathbb N}(g)$ and quantified $n\in\mathbb N$ in the statement; used the same $k$ in the proof and in the numeral $\underline{k(n)}$. |
| F48 | Typed $\iota_K:\operatorname{Th}(K)\hookrightarrow\mathcal G_{\mathbb N}S$ and its inverse image with the same notation as the soundness proposition. |
| F49 | Used $\psi_B$ for a formula defining a recursive set in the cited historical criterion; $\beta$ remains the odd-output predicate. |
| F50 | Named $P$ and $N$ as the partial identities on $C$ and its complement in $\mathbb N$, respectively. |
| F51 | Called the new axiom presentation $\Gamma'$ and named both of its disjoint c.e. sets where completeness is used. |
| F52 | Used $\iota_{\mathrm{PA}}$ and $\iota_{\mathrm{rec}}$ for the two inclusion functors throughout the arithmetic constructions. |
| F53 | Used $\pi_E,\pi_{\mathrm{Fm}^n}$ for the product projections in the rule tuple and $w$ for the isomorphism from the predicate presentation of the parameterized sentence-derivation object. |
| F54 | Used $\kappa_{\mathbf Y}$ for the counit; $\epsilon_e$ remains the numeral morphism. |
| F55 | Used $H^{\mathrm{all}}$ for the family inference endofunctor to distinguish $H_e$ on the numeral fiber. |
| F56 | Wrote $(Q,q)=\Psi_e\mathbf Y$ and $b_{\mathbf Y}$, including the input to $\Xi_e$, the component of $\xi$, conjugation by the counit, and the exhibited algebra isomorphism. Multiplication order is unchanged. |
| F57 | Specified $\operatorname{Prov}(\underline e,z)$ and $\operatorname{Prov}_e(z)$ as the two predicates equivalent under the hypothesis that $z$ is a sentence code. |
| F58 | Named Pour-El’s total recursive function $f$, distinct from the morphism $g$ obtained by the Turing property. |
| F59 | Named the independent sentence in the definition $\sigma_e$; $\varphi_e$ remains the partial function computed by program $e$. |
| F60 | Defined the dimension of $(m,A)$ and typed the two dimension indices before displaying $Q(f)$. |
| F61 | Defined $e_U:\omega\rightharpoonup\omega$ as the partial identity on a c.e. subset $U$ of $\mathbb N$. Used it for coded carriers and both numerical diagonal restriction idempotents. |
| F62 | Used $\widehat D_e$ for the image of $\operatorname{dom}e$ under the numerical coding bijection, including all restrictions and composites; $D_e$ continues to denote the interpreted subset of $X_M$ in §7. |
| F63 | Used $r,s$ as the two dimension indices, $A$ as the source of the coproduct pullback and $h'$ for the coequalizer factor. The later $m,n$ denote monomorphisms. The carrier is written $\lvert C\rvert$. |
| F64 | Used $h_{\mathrm{Tm}},h_{\mathrm{Fm}}$ for the two components in the numerical fold, matching their earlier names. |
| F65 | Cited the numerical realization proposition by label and specified the axiom subobject of $T$. |
| F66 | Tracked the predicate $C_n$ and its isomorphism $j_n$ from the proof constructing the derivations. Its standard interpretation is $\eta_n$. In that earlier proof $u_n$ is an index for the premise morphism. |
| F67 | Identified $\operatorname{Prov}_T$ as the earlier predicate $\operatorname{Prov}_\Gamma$ at $\Gamma=T$. |
| F68 | Used $S_Q=Q(S)$ for the numerical sentence object and retained $\mathscr S_{\mathrm{rec}}$ for the category. |
| F69 | Used $\nu_Q,\theta_Q$ for the transported morphisms in the numerical presentation, consistently in the comparison, numerical incompleteness, and subsequent description of domains. The tagged syntactic morphisms retain their types between the chosen syntactic objects. |
| F70 | Used $\zeta$ for the coproduct isomorphism in all three arithmetic occurrences and reserved $\xi$ for the earlier natural isomorphism of inference endofunctors. |
| F71 | Specified that the joins are joins of restriction idempotents on $S_Q$ in $\mathscr S_{\mathrm{rec}}$. |
| F72 | Used $\mathrm{ax}$ for the signed axiom morphism and explicitly introduced $t_\pm$ as the sentence subobject generated as a theory by its image. |
| F73 | Used $\ell$ for the finite list of positive labels and kept $L$ for the logical-axiom object. |

## Five items from writing-1 in the same source files

| Finding | Disposition |
|---|---|
| F49 | All arithmetic numerals in §§6–8 use an underline; overlines remain on restriction morphisms. |
| F50 | Used $\operatorname{pair}(a,x)$ for the evaluator’s own pairing, including its nested use and the coding of computation traces. The numerical product coding is $\langle a,x\rangle$ and $[f,g]$ denotes categorical copairing. |
| F51 | Introduced Montagna’s $S'$ and Di Paola and Montagna’s $S'_T$ before describing their pointwise relation. |
| F52 | Identified Montagna’s $S$ explicitly as the set presentation of $S_{\mathrm{PA}}$ in the discussion of $\Pi_T$. |
| F53 | Used $g_1,g_2$ for the morphism classes in the range-agreement verification. The subsequent $h$ is a program index. |

The map and formula changes preserve the types of the rule and conclusion morphisms, the order of functor composition and inverse images, and the hypotheses of the arithmetic results. The supplementary edits name the code objects in the substitution statement, the component of the truth factorization, and the parameters of the ultrapower in the relevant statements. The editorial pass does not supply a whole-manuscript Lean audit.

A further check of F25 identified an implicit coding choice in the proof of derivation initiality. The tuple codes used for the powers $(F')^n$ and the node constructor are right-associated iterates of the numerical pairing, with $\operatorname{tuple}_0()=0$ and $\operatorname{tuple}_1(z)=z$. Every binary pair code is at least either entry, so every nonempty tuple code is at least each child code. The outer successor in the node code makes that inequality strict, also at arity one. At arity zero there are no children to bound. These codings are chosen in the proof, with no hypothesis on the theory or rule family added.
