# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Witold Sikora’s Question 9.2 on the clipped Alon–Tarsi collapse error

## Original statement

    Let $\chi=\chi(G)$ and let $f(G)$ be the least nonnegative integer $k$ such that $\operatorname{AT}(G\vee K_k)=\chi+k$, where $G$ is joined with the $k$-vertex clique. For each proper colour partition $\pi=(V_1,\ldots,V_\chi)$, let $M_\pi$ have one vertex per class, with $\max\{1,e(V_i,V_j)-|V_i|-|V_j|+2\}$ parallel edges between the vertices corresponding to $V_i$ and $V_j$ for each $i<j$. $e(V_i,V_j)$ counts the edges of $G$ between those classes. Does there exist a function $B\colon\mathbb{N}\to\mathbb{N}$ such that for every such graph $G$,
    
    $$\left|f(G)-\max_{\pi}\bigl(\operatorname{AT}(M_\pi)-\chi\bigr)\right|\le B(\chi).$$

## Source or original work

    Witold Sikora. An Alon–Tarsi analogue of Ohba’s theorem. arXiv:2611.37757v1, 27 November 2026. Section 9, Question 9.2, pp. 20–21. Equation (1.1), p. 2, gives the unclipped multiplicity, and Question 9.2 clips it below at one. Theorem 1.1, p. 2, gives existence of the join threshold. Version 2 repeats Question 9.2 on p. 24.

## Definitions and assumptions

    The input graph $G$ is finite, simple and nonempty, and may be disconnected. The maximum ranges over every partition of its vertex set into exactly $\chi(G)$ nonempty independent sets. For a graph or loopless multigraph $H$, its graph polynomial is the product of $x_u-x_v$ over its edges, with a factor for each parallel edge. $\operatorname{AT}(H)$ is the least integer $d$ for which this polynomial has a nonzero integer coefficient on a monomial with every exponent strictly below $d$. In the join $G\vee K_k$, each new vertex is adjacent to all old vertices and to the other new vertices.
