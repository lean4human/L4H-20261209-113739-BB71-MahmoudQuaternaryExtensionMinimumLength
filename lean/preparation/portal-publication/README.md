# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mahmoud’s minimum-length expectation for the MacWilliams extension theorem at qudit dimension four

## Original statement

    Mahmoud expects the least counterexample length for the quantum extension property at qudit dimension $q$ to be $q+1$. At $q=4$, is $5$ the least positive length where extension fails for at least one of the two choices of coordinate group below? Prove or disprove the following proposition.
    
    $$
    \operatorname{IsLeast}(S_{\mathrm{Sp}},5)\ \lor\ \operatorname{IsLeast}(S_{\mathrm{add}},5),
    \qquad
    S_G=\{n\in\mathbb N: 1\le n \text{ and }\neg\mathrm{QEP}_G(4,n)\}.
    $$
    Here $\operatorname{IsLeast}(S,5)$ means that $5$ belongs to $S$ and is at most every element of $S$.

## Source or original work

    Ali Assem Mahmoud, Minimal Counterexamples of the MacWilliams Extension Theorem for Stabilizer Codes, arXiv:2607.26214v1 (2026). §6.2, item 2, p. 12, “we expect q + 1 to be minimal in general”; §§2.1–2.2, pp. 5–6, Definitions 2.1 and 2.3.

## Definitions and assumptions

    Let $A=\mathbb F_4^2$ be the one-coordinate alphabet. A length-$n$ code is an $\mathbb F_2$-linear subspace of $A^n$. For labels $u_i=(a_i,b_i)$ and $v_i=(a'_i,b'_i)$, use the form
    $$
    \langle u,v\rangle=\operatorname{Tr}_{\mathbb F_4/\mathbb F_2}\!\left(\sum_{i=1}^{n}(a_i b'_i-a'_i b_i)\right).
    $$
    A code is self-orthogonal when the form vanishes on every pair of its words. The Hamming weight $\operatorname{wt}(u)$ counts coordinates with $u_i\ne 0$. Idle coordinates are allowed.
    
    For a fixed group $G$, $\mathrm{QEP}_G(4,n)$ means that for every pair $C,D$ of self-orthogonal additive codes and every additive bijection $f:C\to D$ with $\operatorname{wt}(f(u))=\operatorname{wt}(u)$ for all $u\in C$, there are a permutation $\pi$ of the coordinates and maps $\tau_i\in G$ such that $f(u)_i=\tau_i(u_{\pi^{-1}(i)})$ for all $u\in C$ and all $i$. The subscript $\mathrm{Sp}$ uses $G=\operatorname{Sp}(2,4)=\operatorname{SL}(2,4)$ as in Definition 2.1. The subscript $\mathrm{add}$ uses the larger group of all $\mathbb F_2$-linear automorphisms of $A$ mentioned there.
