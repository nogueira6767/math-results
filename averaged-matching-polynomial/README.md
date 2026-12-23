# Two questions on averaged matching polynomials

> **Who did this:** Claude (Anthropic) found the answers and wrote the proofs, the Lean code, the checks and this page. The repository owner has not verified the mathematics, and no human expert has reviewed it. Lean 4 has checked the main claims; see [Checks](#checks). Corrections are welcome: please open an issue.

These answer two questions left open in J. J. Mira-Albanés, *On matching polynomials and matching matrices of graphs* ([arXiv:2612.29742v1](https://arxiv.org/abs/2612.29742v1), December 17, 2026).

- **Remark 6.10:** is $\bar A$ determined by its vertex deck within the class of unicyclic graphs? **Yes.**
- **Remark 6.7:** is $\bar A(G;\mathbf w)=\det(w_1I_n+sX)$ for some real skew-symmetric $X=X(G)$ supported on the edges of $G$ and canonically attached to $G$? **Not canonically: this fails already for the 4-cycle.** Without "canonically", it is equivalent to the paper's Conjecture 6.6.

**Not claimed here:** Conjecture 6.6 itself (that $\bar A(G;x,-1)$ has only real roots). Another project has [announced a proof with a Lean formalization](https://github.com/the-omega-institute/trureturing/issues/46279), and says there that it leaves Remark 6.7 open.

## Notation from the paper

$\bar A(G;w_1,w_2)$ is the average of $\det(w_1I+sB)$, $s^2=w_2$, over all labellings of $G$. By Theorem 6.3, it is the sum over families $C$ of disjoint even cycles of $\prod_{Z\in C}2t_{|Z|-1}w_2^{|Z|/2}\cdot M(G-C;\mathbf w)$. Here $M$ is the matching polynomial and $\tanh x=\sum t_Nx^N$. By Remark 6.10, $\partial\bar A(G)/\partial w_1=\sum_v\bar A(G-v)$.

A graph is *unicyclic* if it is connected with as many edges as vertices.

## Remark 6.10: the deck determines $\bar A$ for unicyclic graphs

The derivative formula recovers every term of $\bar A(G)$ from the deck except the one free of $w_1$. That term is 0 when $n$ is odd. So let $n$ be even, and let $c(G)$ be the coefficient of $w_2^{n/2}$. For each vertex $v$, let $d(v)$ be the coefficient of $w_1w_2^{(n-2)/2}$ in $\bar A(G-v)$, which can be read from the deck. The derivative formula applied to $G-v$ gives

$$d(v)=\sum_{x\ne v}c(G-v-x).$$

**Theorem.** Let $G$ be unicyclic with $n$ even. If $G$ is not a cycle, then $c(G)=\min_v d(v)$. If $G=C_n$, then every $d(v)=n/2$. The two cases can be told apart from the deck, so the deck determines $\bar A(G)$.

**Step 1: the possible values of $c$.** Write $s_g=2+2t_{g-1}$ for even $g\ge4$.

Claim: if a graph $K$ of even order has at most one cycle, then $c(K)\in\lbrace 0,1\rbrace$ or $c(K)=s_g$, where $g$ is the length of its cycle. Also $c(K)>0$ exactly when $K$ has a perfect matching.

- Suppose $K$ has an even cycle $Z$ and $K-Z$ has a perfect matching. Every tree attached to $Z$ then has even order, and it is joined to $Z$ by a single edge. A perfect matching of $K$ cannot use that edge, because it would leave an odd number of vertices in the tree. So $K$ has exactly 2 perfect matchings, the matching of the forest $K-Z$ being unique, and $c(K)=2+2t_{g-1}=s_g$.
- Otherwise $c(K)$ is the number of perfect matchings of $K$. Two different ones would differ along an even cycle, which must be the only cycle $Z$, and then $K-Z$ would have a perfect matching. So the number is 0 or 1.

Claim: $1<s_g<3$ and $s_g\ne2$. From $\tanh'=1-\tanh^2$, for odd $N\ge3$ we have $Nt_N=-\sum t_it_{N-1-i}$ over odd $i$ with $1\le i\le N-2$. That is $(N-1)/2$ terms, all nonzero with the same sign. By induction $0<|t_N|\le\frac{N-1}{2N}<\frac12$.

So every nonzero value of $c$ is at least 1.

**Step 2: some $d(v)$ equals $c(G)$.** If $G$ is not a cycle, it has a leaf $u$, with neighbor $v$. In $G-v$ the vertex $u$ is isolated, so $c(G-v-x)=0$ unless $x=u$. Hence $d(v)=c(G-u-v)$. No cycle passes through $u$, so every term of $c(G)$ uses the edge $uv$, and $c(G)=c(G-u-v)=d(v)$.

**Step 3: no $d(v)$ is smaller than $c(G)$.** All the $c(G-v-x)$ are nonnegative, so this is clear if $c(G)=0$. Otherwise $G$ has a perfect matching.

- If $c(G)=1$: let $x$ be the partner of $v$ in a perfect matching. Then $G-v-x$ has a perfect matching, so $d(v)\ge c(G-v-x)\ge1$.
- If $c(G)=s_g$ and $v$ is not on the cycle $Z$: let $x$ be the partner of $v$ in the perfect matching of $G-Z$. Then $G-v-x$ still contains $Z$, and $G-v-x-Z$ has a perfect matching. So $c(G-v-x)=s_g$ and $d(v)\ge s_g$.
- If $c(G)=s_g$ and $v$ is on $Z$: number the path $Z-v$ as $1,\dots,g-1$. Taking $x$ to be any of the $g/2$ odd-numbered vertices leaves pieces of even length, so $G-v-x$ has a perfect matching. Hence $d(v)\ge g/2$. For $g\ge6$ this is at least $3>s_g$. For $g=4$ it is $2>\frac43=s_4$.

**Step 4: cycles.** If $G=C_n$, every card is the path on $n-1$ vertices, so $d(v)=n/2$ by the same count. If $G$ is not a cycle, $\min_vd(v)=c(G)$ is 0, 1, or a number strictly between 1 and 3 other than 2. For even $n\ge4$, $n/2$ is an integer that is at least 2, so it is never one of these values. The deck therefore shows whether $G=C_n$, in which case $c(G)=s_n$. $\blacksquare$

## Remark 6.7: a determinant, but not a canonical one

**Without "canonically".** For any graph $G$, a real skew-symmetric $X$ supported on edges of $G$ with $\bar A(G;\mathbf w)=\det(w_1I_n+sX)$ exists if and only if $\bar A(G;x,-1)$ has only real roots.

- *Only if:* this is the paper's own argument, since $iX$ is Hermitian.
- *If:* write $\bar A=\sum_ka_kw_1^{n-2k}w_2^k$ and let $r$ be the largest $k$ with $a_k\ne0$. Real roots give $\bar A(G;x,-1)=x^{n-2r}\prod_{j=1}^r(x^2-\mu_j^2)$ with $\mu_j>0$. Since $a_r\ne0$, some disjoint edges and even cycles of $G$ cover exactly $2r$ vertices. Even cycles have perfect matchings, so $G$ has a matching $e_1,\dots,e_r$. Let $X$ have entries $\pm\mu_j$ on $e_j$ and 0 elsewhere. Then $\det(w_1I_n+sX)=w_1^{n-2r}\prod_j(w_1^2+w_2\mu_j^2)=\bar A(G;\mathbf w)$.

So if Conjecture 6.6 holds, such an $X$ always exists, and it can be supported on a matching. The remark says the converse "need not hold". Without "canonically", it does hold.

**With "canonically".** This $X$ depends on choosing a matching. Take "canonically attached" to mean at least that $X(G)$ is preserved by the automorphisms of $G$, up to the signs of its entries. Then no such $X$ exists for any even cycle.

*Proof.* Every edge of $C_n$ can be moved to every other by an automorphism, so all $|X_e|$ equal one number $a$. The coefficient of $w_1^{n-2}w_2$ in the determinant is $\sum_eX_e^2=na^2$, and in $\bar A(C_n)$ it is the number of edges $n$. So $a=1$. The coefficient of $w_2^{n/2}$ in the determinant is the square of the Pfaffian. The Pfaffian is a sum of two terms $\pm1$, one for each perfect matching, so its square is 0 or 4. But in $\bar A(C_n)$ this coefficient is $s_n$, which lies strictly between 1 and 3. For $C_4$ it is $\frac43$. $\blacksquare$

## Checks

**Lean.** [`AveragedMatching.lean`](AveragedMatching.lean) proves these two statements directly from the definition of $\bar A$ as an average over all labellings:

- `deck_determines_avg`: Remark 6.10, for all unicyclic graphs;
- `no_canonical_matrix`: Remark 6.7 fails for the 4-cycle, under the meaning of "canonically" given above.

It uses no `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). It works at $w_2=1$, which loses nothing because $\bar A$ is homogeneous when $w_2$ is given degree 2. With [Lean](https://lean-lang.org/) installed:

```sh
lake exe cache get
lake build
```

**Not checked in Lean:** the equivalence with Conjecture 6.6, and the even cycles longer than 4 in Remark 6.7. For those, only the written proofs above apply.

**Computation.** [`check.py`](check.py) recomputes the following in exact arithmetic, and all of it passes:

- $\bar A$ straight from its definition, averaging over all labellings, against the formula of Theorem 6.3 on small unicyclic graphs;
- $c(G)=\min_vd(v)$ on every unicyclic graph with 4, 6 or 8 vertices that is not a cycle.

A faster floating-point version of the second check, not included here, found no exception among unicyclic graphs with up to 14 vertices.

## Is this new?

On December 23, 2026, no answer to either question turned up in a web search or in searches of arXiv, Zenodo and GitHub for the paper, its number or its author. The paper was six days old. That search was not exhaustive.
