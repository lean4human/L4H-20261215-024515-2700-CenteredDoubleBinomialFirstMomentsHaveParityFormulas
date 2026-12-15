# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Parity Formulas for First Moments of Centered Double Binomial Sums

## Original statement

    Fix a positive integer $\alpha$ and define
    
    $$
    S_{\alpha,1}(n)=\sum_{i=-n}^{n}\sum_{j=-n}^{n}
    \binom{2n}{n+i}\binom{2n}{n+j}\left|i^{\alpha}-j^{\alpha}\right|.
    $$
    
    Must there exist polynomials $P,Q\in\mathbb{Q}[X]$, depending on $\alpha$, such that $Q(n)\ne 0$ for every nonnegative integer $n$ and the following identity holds for every such $n$?
    
    $$
    S_{\alpha,1}(n)=\frac{P(n)}{Q(n)}
    \begin{cases}
    \binom{2n}{n}^{2}, & \text{if }\alpha\text{ is even},\\
    \binom{4n}{2n}, & \text{if }\alpha\text{ is odd}.
    \end{cases}
    $$

## Source or original work

    Richard P. Brent, Hideyuki Ohtsuka, Judy-anne H. Osborn, and Helmut Prodinger, Some Binomial Sums Involving Absolute Values, arXiv:1411.1477v1 (2014), Section 5, page 9, after equation (5.1). The final paragraph of Section 7 restates the conjecture.

## Definitions and assumptions

    The outer exponent is one. The indices $i,j$ run over the integers from $-n$ through $n$, including both endpoints. For a nonnegative integer $N$, the binomial coefficient $\binom{N}{k}$ is zero for $k<0$ or $k>N$. The parameter $n$ ranges over the nonnegative integers, including zero.
