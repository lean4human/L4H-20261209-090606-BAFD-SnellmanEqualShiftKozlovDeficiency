# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Snellman’s equal-shift Kozlov deficiency divisibility question

## Original statement

    For every integer $n\ge 1$, let $S_n$ be the set of $f$-vectors of simplicial complexes on $[n]=\{1,\dots,n\}$ that contain every vertex. A complex is a family of subsets of $[n]$ closed under taking subsets, and coordinate $k$, for $0\le k\le n$, counts faces with $k$ vertices. Let $\operatorname{Koz}(n)=\operatorname{conv}_{\mathbb R}(S_n)$.
    
    For every positive integer rank $r$, define
    $$
    a_n(r)=\#\left\{\sum_{i=1}^{r}v_i\,\middle|\,v_i\in S_n\right\},
    \qquad
    L_n(r)=\#\left(\mathbb Z^{n+1}\cap r\operatorname{Koz}(n)\right).
    $$
    Is $X(X+1)$ a divisor of $L-A$ in $\mathbb Q[X]$ for every $n\ge 1$ and every pair of polynomials $A,L\in\mathbb Q[X]$ satisfying $A(r)=a_n(r)$ and $L(r)=L_n(r)$ for all positive integers $r$?

## Source or original work

    Jan Snellman, Hilbert functions over the exterior algebra and f-vectors in higher rank III: Lattice points of the Kozlov polytope, arXiv:2611.26110v1 (19 November 2026), DOI 10.48550/arXiv.2611.26110. §10, item 2 (Fill rates), final equal-shift divisibility question, printed p. 52. The proper carrier and the shifted hull are in §1.1, equations (2)–(3), p. 3, and §2.2, p. 6. Corollaries 34–35 are in §6.2, pp. 30–31.

## Definitions and assumptions

    All $r$ shifts are zero in the paper’s normalization, so the equal-shift polytope is $r\operatorname{Koz}(n)$. Each complex contains the empty face and all singletons. The $r$ summands may repeat, and $a_n(r)$ counts distinct sums. The convex hull and dilation are over $\mathbb R$. Corollary 34 gives polynomiality of the two counts, and agreeing at all positive ranks determines each polynomial uniquely.
