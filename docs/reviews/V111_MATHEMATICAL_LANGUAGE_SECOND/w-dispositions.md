# W dispositions

For v111 at `cb3bd9ed4642ed1995894284f02730d7e486d4da`.

**R/C2 → W/F4. Accept.** Every representation computes the same partial function $f$, so the set of possible preimages of $y$ is fixed. Different searches can select different members of that set. Adopt “Different representations may yield different preimages in this search. For every representation it returns $y$ exactly when $y\in\im(f)$.” Keep the conclusion that a single program computes the partial identity from all names and the separate change to “puts $\tau_a$ in”.

**M/C1 and R/C3 → W/F7. Accept.** The single entry is a sort, and the path's end object is a list. Use “A word for a term or formula encodes a path from the empty stack to the one-entry stack containing its sort.” Keep the instructions to record the constructor and the residual stack and the proof that erasing the recorded stacks recovers the word.

My recommendation and vote are unchanged. No challenge remains open on either W finding.
