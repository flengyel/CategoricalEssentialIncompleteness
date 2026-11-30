# W · Reciprocal reading of Section 7

The revised text resolves W7-01 and R-01. I recommend adopting the four changes in the candidate with SHA-256 `39c39c04b0a9282524ee54a0ab7d923928833bdf5d0b591be39d0c0a2032737f`. I checked the two other initial reports, the four-hunk diff against the frozen v111 section, and the digest of the candidate.

**W7-01 and M's initial vote.** M reconstructs the intended argument correctly. The original sentence left the object obtained by restricting the domain unclear. The revised proof fixes a derivation code $p$, defines its conclusion code $s$ by the actual conclusion function, and uses the previously defined sentence $\varphi_s$. Validity of the root formula therefore gives $K\models\varphi_s$ for every such $p$. This establishes the factorization pointwise and discharges W7-01.

**R-01.** The title “Ultrapower of the soundness factorization” identifies what is transported. The arrows in the statement are those of the factorization in 7.6 after applying the set ultrapower and the comparison isomorphisms. The two formulas following 7.9 already separate derivability from coordinate truth in $K$. The title suffices without a second account of the coordinate criterion. R's corrected example illustrates the distinction even for one index. With empty $\Gamma$ and singleton $K$, $0=1$ holds in $K$ and fails in $\mathbb N$, so by 7.6 it is underivable from $\Gamma$. The arithmetic signature contains both constants. I also checked the printed cross-reference to Appendix A.5 for the seven schemes and relayed the correction to R.

**M-O1.** Omit the proposed closing sentence in 7.5. The statement already identifies the numerical substitution morphisms and cites Proposition 6.7. The last line of the proof completes the semantic induction in $K$. Returning to the numerical construction in $\mathbb N$ there would repeat an earlier identification and obscure which part of the lemma needed the induction.

**W7-02 and W7-03.** Both optional edits are accurate. Removing “covariant” keeps the same source and target. “Two families representing $s$” supplies the common referent required for equality on a member of the ultrafilter. I found no further change necessary.

**Final votes.** On the frozen section, (1) mathematical correction to a numbered conclusion **No**, (2) proof or expository revision required **Yes**. On the revised candidate, (1) **No**, (2) **No**. The candidate preserves all nine conclusions. Its adopted wording is fit for publication.
