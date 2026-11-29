# Independent check of the finite membership lemma

The [draw](draw.json) selected question 2. I read Lemma 6.4 in the frozen manuscript, §6.2, p. 37, `sections/05a-internal-syntax.tex:293–321`, before consulting M, W or R. Write $C(x)$ as $\exists v\,C_0(x,v)$ with a primitive-recursive relation $C_0$. There is one existentially quantified code $b$ of the same length as $a$. For each $i<\operatorname{len}(a)$, check $C_0(a_i,b_i)$. Both checking equal lengths and checking the entries of a supplied pair of finite sequences are primitive recursive. The existential search for $b$ is unrestricted; a decision procedure for $C$ is unnecessary. The forward implication follows by reading the witnesses, and PA proves the converse by induction, appending one witness at a time.

For a fixed family of $m$ alternatives put $C_L(x)=\bigvee_{j<m}(L(x,\underline j)\land D_j(x))$. This finite disjunction of $\Sigma_1$ conditions is $\Sigma_1$, so the same sequence-of-witnesses formula applies. When $m=0$, $C_L$ is false for every entry. The universal condition on entries is then equivalent in PA to $\operatorname{len}(a)=0$; on the empty sequence the empty witness list suffices. No functionality or totality assumption on $L$ occurs.

## Comparison with the independent filings

After recording the calculation above, I compared the answers in [M](m-initial.md), [W](w-initial.md) and [R](r-initial.md). Each independently gave the finite disjunction, the single code for witnesses to all entries, the bounded entry check, and the empty-sequence conclusion. M and R additionally described the induction appending witnesses. All three answers agree with the lemma on the selected question.
