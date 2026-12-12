# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    When outgoing digit sum arcs reach every positive multiple of the greatest common divisor

## Original statement

    Let $s_b(N)$ be the sum of all digits of $N$ in base $b$, including the units digit. Define the set of outgoing digit sum arcs by
    $$
    \operatorname{Out}(s_b,n)=\{u\in\mathbb{Z}_{>0}:\exists N\in\mathbb{Z}_{>0},\ n\mid N\text{ and }s_b(N)=u\}.
    $$
    Determine exactly when
    $$
    \operatorname{Out}(s_b,n)=\{u\in\mathbb{Z}_{>0}:d\mid u\}.
    $$
    Theorem 3 of the paper covers $d=1$. Question 1 asks for a necessary and sufficient condition in the remaining case $d>1$.
    
    Prove that the equality holds if and only if there are integers $e_1,\ldots,e_d$ in the range $0\le e_i<n$ such that
    $$
    n\mid \sum_{i=1}^d b^{e_i}.
    $$
    The exponents may repeat. The Lean target states both directions for every admissible pair $(b,n)$, including $d=1$.
    
    Theorems 1 and 2 show that $s_b(n)\mid d$ is sufficient for the equality. The authors also ask whether it is necessary. The pair $b=10$ and $n=6$ gives a counterexample. Here $d=3$ and $s_{10}(6)=6$. The multiple $12$ of $6$ has digit sum $3$. Concatenating copies of its decimal expansion gives witnesses for all positive multiples of $3$, and Theorem 1 gives the reverse inclusion.

## Source or original work

    Phakhinkon Napp Phunphayap, Passawan Noppakaew, and Prapanpong Pongsriiam, Directed graphs of integers with arcs determined by an arithmetic function, first arXiv version, March 2023. Page ten, Section Three, Question One, on equality in the digit sum arc inclusion.

## Definitions and assumptions

    The base $b$ and the starting vertex $n$ are integers with $b\ge 2$ and $n\ge 1$. Set $d=\gcd(b-1,n)$. Both the endpoint $u$ and the witness $N$ of each arc are positive integers.
