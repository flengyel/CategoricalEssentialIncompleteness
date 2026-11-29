# W1 · Dispositions on the terminology supplement

29 November 2026. Frozen v111 at 727a6d50. Both challenges concern the exact proposed sentence for Proposition 10.2 under W1/F7.

**M1/C4 → W1/F7: sustain.** The two atoms $\theta_j(x)$ and $\theta_j(y)$ at the same vertex use the same constructor map, but if $x\ne y$ their rule labels and their one-edge paths differ. Recording the constructor name alone would lose precisely what relabeling along a transition acts on.

**M2/C3 → W1/F7: sustain.** The internal graph uses all $x\in V_j$ as distinct nullary labels. The phrase “record its outermost constructor” licenses the intended interpretation only when the reader already knows to keep the atom parameter.

The common replacement is: “To obtain the path of a formula, process its immediate subformulas recursively in their specified order, then record its outermost constructor together with the atom label in the atomic case.” The remaining statements about reconstructing formulas and relabeling atoms retain their stated meaning. For §6.2, where symbol and variable labels can occur, the general formulation is “Encode the immediate subterms or subformulas in their specified order and concatenate their words. Then append the entry for the outermost constructor, including its label when required.” This preserves the existing convention that a quantifier has the body as its only recursively encoded argument and carries the bound-variable label on its own entry. No proof vote changes.
