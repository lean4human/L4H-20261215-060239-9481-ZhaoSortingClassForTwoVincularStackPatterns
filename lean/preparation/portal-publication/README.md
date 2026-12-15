# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting the sorting class of the stack avoiding 1-23 and 1-32 (Zhao’s Table 4 conjecture)

## Original statement

    Let $\mathrm{SC}_{1\underline{23},\,1\underline{32}}$ be the right-greedy stack-sorting map whose stack simultaneously avoids the vincular patterns $1\underline{23}$ and $1\underline{32}$. Define $\mathrm{Sort}_n(\mathrm{SC}_{1\underline{23},\,1\underline{32}})$ to be the set of permutations in $\mathfrak{S}_n$ that this map sends to permutations avoiding the classical pattern $231$. Equivalently, these inputs are sorted to the identity by $s \circ \mathrm{SC}_{1\underline{23},\,1\underline{32}}$, where $s$ is West’s stack-sorting map.
    
    Zhao conjectures that for every positive integer $n$,
    $$
    \bigl|\mathrm{Sort}_n(\mathrm{SC}_{1\underline{23},\,1\underline{32}})\bigr| = 2^n-n.
    $$
    Table 4 identifies this count with OEIS A000325.

## Source or original work

    William Zhao, “Stack-Sorting with Stacks Avoiding Vincular Patterns,” arXiv:2410.17057v1 (2024), Section 5, Table 4, first row, p. 21.

## Definitions and assumptions

    Read the stack from top to bottom and the input from left to right. In each forbidden stack pattern, the second and third positions of an occurrence must be adjacent. The first position may be separated from the second. If pushing the next input onto the stack would create an occurrence of either pattern, pop the top entry to the output and retry the same input. Otherwise push the next input. Once the input is exhausted, pop the remaining stack entries to the output. Classical $231$ in the output has no adjacency requirement.
