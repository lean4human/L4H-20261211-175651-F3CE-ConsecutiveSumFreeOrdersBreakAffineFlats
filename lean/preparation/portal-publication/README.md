# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does sum-freedom at consecutive orders force breaking of affine flats?

## Original statement

    Let $n$ and $k$ be integers with $3<k\le n$, and let $F\colon\mathbb{F}_{2^n}\to\mathbb{F}_{2^n}$ be a polynomial map. If $F$ is both $k$th-order and $(k-1)$st-order sum-free, must $F$ be $k$-breaking? In other words, for every $k$-dimensional affine subspace $A$ over $\mathbb{F}_2$, must the image set $F(A)$ fail to be an affine subspace over $\mathbb{F}_2$ of any dimension?

## Source or original work

    René Rodríguez-Aldama, Ajla Šehović, Enes Pasalic, and Sadmir Kudin, On Different Notions Related to APN Mappings. Open Problem Two at the end of Section Three, Subsection Two, on page fourteen of arXiv version two.

## Definitions and assumptions

    For $d\in\{k-1,k\}$, being $d$th-order sum-free means that $\sum_{x\in A}F(x)\ne 0$ for every $d$-dimensional affine subspace $A$ of $\mathbb{F}_{2^n}$ over $\mathbb{F}_2$. Each input point contributes one summand, even when several points have the same image. The paper uses polynomial map for a self-map of the finite field.
