# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A Clifford weak stabilizer code that is not a stabilizer code

## Original statement

    Does there exist a projective error model $(G,\pi)$ on a nonzero finite-dimensional complex Hilbert space $V$ with a nonzero subspace $W\subseteq V$ that is both a Clifford code and a weak stabilizer code, but is not a stabilizer code?
    
    Equivalently, writing $\mathrm{St}_{(G,\pi)}(V)$, $\mathrm{wSt}_{(G,\pi)}(V)$ and $\mathrm{Cl}_{(G,\pi)}(V)$ for the three collections of codes, does there exist such a model with
    $$
    \mathrm{St}_{(G,\pi)}(V)\ne \mathrm{wSt}_{(G,\pi)}(V)\cap\mathrm{Cl}_{(G,\pi)}(V)?
    $$

## Source or original work

    Jonas Eidesen poses this as Question 11.2 on page 22 of version 3 of Projective error models: Stabilizer codes, Clifford codes, and weak stabilizer codes. Section 5, question one, asks the equivalent equality question on page 15.

## Definitions and assumptions

    A projective error model consists of a finite group $G$ and a map $\pi:G\to\mathrm{U}(V)$ that induces an injective homomorphism $G\to\mathrm{PU}(V)$ and has no invariant subspaces other than zero and $V$. Here $\mathrm{PU}(V)$ is the quotient of the unitary group by scalar unitaries.
    
    Let $\mathbb T=\{z\in\mathbb C:|z|=1\}$. A nonzero subspace $W$ is a weak stabilizer code if there are a subgroup $H\le G$ and a function $f:H\to\mathbb T$ such that
    $$
    W=\{v\in V:\pi(h)v=f(h)v\ \text{for every }h\in H\}.
    $$
    For a stabilizer code the same condition must hold for some normal subgroup of $G$ and some phase function on that subgroup.
    
    A subspace $W$ is a Clifford code if there is a subgroup $L\le G$ such that $W$ is invariant under $\pi|_L$, the restriction $\rho=(\pi|_L)|_W$ on $W$ is irreducible, and the projective induction $\operatorname{Ind}_L^G\rho$ is equivalent to $\pi$. The induction uses the multiplier of $\pi$.
