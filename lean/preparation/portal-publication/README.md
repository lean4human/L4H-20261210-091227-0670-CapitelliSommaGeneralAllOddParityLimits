# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Capitelli–Somma exact parity limits for all-odd randomized subtraction games

## Original statement

    Let $S\subset\mathbb Z_{>0}$ be a finite nonempty set of odd integers with $\gcd S=1$. At a pile of size $n\ge 0$, a player chooses uniformly among legal subtractions $A_n=\{s\in S:0<s\le n\}$, and loses when $A_n=\varnothing$. The next player's winning probability $a_n^S$ is determined by
    
    $$
    a_n^S=\begin{cases}
    0,& A_n=\varnothing,\\
    1-\dfrac{1}{|A_n|}\displaystyle\sum_{s\in A_n}a_{n-s}^S,& A_n\ne\varnothing.
    \end{cases}
    $$
    
    What are the exact limits of the even and odd subsequences for arbitrary such $S$? Define
    
    $$
    b_n=(-1)^n(1-2a_n^S),\qquad D=\sum_{s\in S}s,\qquad L=\frac{1}{D}\sum_{s\in S}\sum_{r=0}^{s-1}b_r.
    $$
    
    Prove the finite-prefix formulas
    
    $$
    \lim_{n\to\infty}a_{2n}^S=\frac{1-L}{2},\qquad
    \lim_{n\to\infty}a_{2n+1}^S=\frac{1+L}{2}.
    $$
    
    For an exact rational computation, define $q_n\in\mathbb Q$ using the signed averaging recurrence
    
    $$
    q_n=\begin{cases}
    (-1)^n,& A_n=\varnothing,\\
    \dfrac{1}{|A_n|}\displaystyle\sum_{s\in A_n}q_{n-s},& A_n\ne\varnothing,
    \end{cases}
    \qquad L_{\mathbb Q}=\frac{1}{D}\sum_{s\in S}\sum_{r=0}^{s-1}q_r.
    $$
    
    Show also that the real embedding of $L_{\mathbb Q}$ equals $L$. Hence both displayed limits are rational.

## Source or original work

    Nicolás Capitelli and Francisco Somma, On sequences arising from randomizing subtraction games, arXiv:2405.19593v1 (30 May 2024), DOI 10.48550/arXiv.2405.19593. §3, p. 7, opening paragraph identifying the exact limits of the even and odd subsequences as unresolved in the general all-odd case. §4.1, p. 9, final sentence, proposes specific sets and the complete three-move case. The game is defined in §1, pp. 1–2, equations (1)–(2).

## Definitions and assumptions

    The subtraction set is finite, contains only positive odd integers and has gcd one. The same subtraction set is used at every position, and every legal move is chosen with equal probability. Pile sizes range over the nonnegative integers.
