# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Reconstructing a partition from its pairwise products and weight

## Original statement

    For every integer $n\ge 0$ and any two partitions $\lambda$ and $\mu$ of $n$, $\operatorname{pre}_2(\lambda)=\operatorname{pre}_2(\mu)$ if and only if $\lambda=\mu$.

## Source or original work

    Cristina Ballantine, George Beck and Mircea Merca, Partitions and elementary symmetric polynomials - an experimental approach, arXiv 2408.13346v1, Section 4, Conjecture 2.

## Definitions and assumptions

    A partition of $n$ is a weakly decreasing list $\lambda=(\lambda_1,\ldots,\lambda_\ell)$ of positive integers summing to $n$. Its length is $\ell$. The empty list is the unique partition of $0$.
    
    For $k\ge 1$, the parts of $\operatorname{pre}_k(\lambda)$ are the products $\lambda_{i_1}\cdots\lambda_{i_k}$ over all choices $1\le i_1<\cdots<i_k\le\ell$. Each choice of positions contributes one part, and equal products retain their multiplicities. Equality of images is equality of the multisets of parts. If $\ell<k$, the image is the empty partition.
