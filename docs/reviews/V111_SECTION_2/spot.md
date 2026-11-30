# Sampled question on retracts

For every object $X$, choose $m_X:X\to U$ and $r_X:U\rightharpoonup X$ with $r_Xm_X=1_X$. Only the section $m_X$ must be total. Indeed, $r_Xm_X\bar m_X=r_Xm_X$ by the restriction axiom $m_X\bar m_X=m_X$, so $\bar m_X=1_X$. The full recognition criterion also requires a Turing morphism $U\times U\rightharpoonup U$ in the cartesian restriction category. [Frozen §2, lines 219–229](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/55c08b3a30583d55076e45c2b2efda75c0b7272e/manuscript/latex/sections/02-categorical-preliminaries.tex#L219-L229) · [Cockett and Hofstra, *Introduction to Turing categories*, §3.1, Theorem 3.4](https://www.academia.edu/31034850/Introduction_to_Turing_categories)

For example, in sets and partial functions, take $X=\varnothing$ and $U=\{0\}$. The unique $m_X$ is total and the nowhere-defined $r_X$ satisfies $r_Xm_X=1_{\varnothing}$. There is no total function from $U$ to $X$. Thus $X$ is a retract of $U$ in the partial-map category and fails to be one in its category of total maps. This example concerns the retract condition alone.

I read the frozen section and the original recognition theorem before consulting any panel filing.
