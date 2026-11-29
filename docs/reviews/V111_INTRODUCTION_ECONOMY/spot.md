# Sampled question 3. Separators and uniform oracle computations

Fix a Miller sequence $a$ and let $P_a$ be the set of its binary names. Corollary 9.4 distinguishes a separator computed from a specified name from a single separator computed from **every** name. One program reading the first digit of each coordinate decides
\[
 C_p=\{n:p(\langle n,0\rangle)=0\},\qquad
 L_a=\{n:a(n)<1/2\}\subseteq C_p\subseteq\mathbb N\setminus\{n:a(n)>1/2\}.
\]
The program index is fixed, while its output set can depend on $p$. At a coordinate equal to $1/2$, the expansions $0.1000\ldots$ and $0.0111\ldots$ give different answers. The excluded assertion would provide **both** one set $C$ with $L_a\subseteq C\subseteq\mathbb N\setminus R_a$ **and** one index $d$ such that $\Phi_d^p(n)=\chi_C(n)$ for every $p\in P_a$ and every $n$. Its two complementary partial identities would separate $1_{L_a}$ and $1_{R_a}$ in $\mathcal E_a$. Pulling them back along the recursive $h$ of Lemma 9.3 contradicts inseparability of the diagonal pair. [Corollary 9.4, p. 68](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/fff317617386c627d01313c6f71102c13365b366/manuscript/latex/sections/04-miller-sequences.tex#L304-L326)

There is also a uniform **semidecision** hypothesis in Theorem 9.7. For an extension with axiom set $\Gamma$, one index $e$ must satisfy $\Phi_e^p(s)\mathord\downarrow$ exactly when $s\in\Gamma$, on every name $p\in P_a$. Here both $\Gamma$ and $e$ are fixed as $p$ varies. The index may depend on the chosen axiom set. [Semidecidable subsets](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/fff317617386c627d01313c6f71102c13365b366/manuscript/latex/sections/04-miller-sequences.tex#L341-L352) · [Theorem 9.7, p. 71](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/fff317617386c627d01313c6f71102c13365b366/manuscript/latex/sections/04-miller-sequences.tex#L526-L535)

I used the frozen manuscript at `fff317617386c627d01313c6f71102c13365b366`, manifest digest `49c41cb5c11b651a0d3aa3b391fd82b4147ab7dc565778480dac2e60d0d5fe91`, before consulting any panel answer.
