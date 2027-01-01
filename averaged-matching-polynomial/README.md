# Two questions on averaged matching polynomials

> **Review status:** Awaiting full human review. Emailed on December 23, 2026 to the author of the questions.
>
> **Who did this:** Claude (Anthropic) found the answers and wrote the proofs, the Lean code, the checks and this page. The repository owner has not verified the mathematics, and no expert review of it is public yet. Lean 4 has checked the answers to both questions; see [Checks](#checks). Corrections are welcome: please open an issue.

**Paper:** [`paper.pdf`](paper.pdf) (source: [`paper.tex`](paper.tex)). It is a preprint-style write-up of the problem and the proof below.

## In plain words

A graph is a set of points (*vertices*) with lines (*edges*) between some of them. J. J. Mira-Albanés attaches to each graph $G$ a polynomial $\bar A(G)$, defined below as an average of determinants. The paper leaves two questions about it open, and this page answers both.

**Question 1 (Remark 6.10).** Remove one vertex from the graph and write down the polynomial of what is left. Do this for each vertex in turn. The resulting collection of polynomials is called the *deck*. Does the deck tell you the polynomial of the whole graph? The paper asks this for *unicyclic* graphs, which are connected graphs with exactly one cycle. **Yes, it does.**

*Why it matters:* it is a version of a famous unsolved question in graph theory, the reconstruction problem, which asks whether a graph can be recovered from the pieces left after removing one vertex at a time.

**Question 2 (Remark 6.7).** The polynomial is an average of many determinants. Is it also a single determinant, of a matrix that comes naturally from the graph? **Not naturally: this fails for every cycle of even length, already for the cycle with 4 vertices.** If the matrix is allowed to depend on arbitrary choices, the question turns out to be the same as another open problem from the paper, Conjecture 6.6.

*Why it matters:* writing the polynomial as a determinant of this kind would show at once that certain roots are all real numbers, which is what Conjecture 6.6 claims.

**Source:** J. J. Mira-Albanés, *On matching polynomials and matching matrices of graphs* ([arXiv:2612.29742v1](https://arxiv.org/abs/2612.29742v1), December 17, 2026).

**Not claimed here:** Conjecture 6.6 itself, that $\bar A(G;x,-1)$ has only real roots. Another project has [announced a proof with a Lean formalization](https://github.com/the-omega-institute/trureturing/issues/46279), and says there that it leaves Remark 6.7 open. On December 26, 2026, that announcement was still under review by the project itself.

## Definitions and facts from the paper

Let $G$ have $n$ vertices.

**The polynomial $\bar A$.** A *labelling* numbers the vertices from 1 to $n$. It gives a matrix $B$ with one row and one column for each vertex. For an edge $uv$, the entry $B_{uv}$ is $1$ if $u$ has the smaller number and $-1$ if $v$ has. All other entries are 0. So $B$ is *skew-symmetric*, meaning $B_{vu}=-B_{uv}$. Then $\bar A(G;w_1,w_2)$ is the average of $\det(w_1I+sB)$ over all $n!$ labellings, where $s$ is a symbol with $s^2=w_2$. We also write $\mathbf w$ for the pair $(w_1,w_2)$.

**The matching polynomial $M$.** A *matching* is a set of edges with no vertex in common. It is *perfect* if it covers every vertex. If $m_k$ is the number of matchings with $k$ edges, then $M(G;\mathbf w)=\sum_km_kw_1^{n-2k}w_2^k$.

**Theorem 6.3 of the paper.** Let $t_N$ be the coefficients of $\tanh x=\sum t_Nx^N=x-\frac13x^3+\frac2{15}x^5-\cdots$. Write $|Z|$ for the number of vertices of a cycle $Z$, and $G-Z$ for $G$ with those vertices removed. Then

$$\bar A(G;\mathbf w)=\sum_C\Big(\prod_{Z\in C}2t_{|Z|-1}w_2^{|Z|/2}\Big)M(G-C;\mathbf w),$$

where $C$ runs over all sets of cycles of even length with no vertex in common, including the empty set. If $G$ has only one cycle $Z$, and its length $g$ is even, there are just two terms:

$$\bar A(G;\mathbf w)=M(G;\mathbf w)+2t_{g-1}w_2^{g/2}M(G-Z;\mathbf w).$$

If $G$ has no even cycle, then $\bar A(G;\mathbf w)=M(G;\mathbf w)$.

**Example.** The cycle $C_4$ has 4 edges and 2 perfect matchings, so $M(C_4;\mathbf w)=w_1^4+4w_1^2w_2+2w_2^2$. Since $2t_3=-\frac23$, we get $\bar A(C_4;\mathbf w)=w_1^4+4w_1^2w_2+\frac43w_2^2$.

**The derivative formula (Remark 6.10 of the paper).** Write $G-v$ for $G$ with the vertex $v$ removed. Then

$$\frac{\partial\bar A(G)}{\partial w_1}=\sum_v\bar A(G-v).$$

## Remark 6.10: the deck determines $\bar A$ for unicyclic graphs

**What has to be found.** The deck is the collection of the polynomials $\bar A(G-v)$, one for each vertex $v$. By the derivative formula it determines $\partial\bar A(G)/\partial w_1$, and so every term of $\bar A(G)$ that contains $w_1$. Only the term without $w_1$ is missing. When $n$ is odd there is no such term, and we are done.

So let $n$ be even, and let $c(G)$ be the coefficient of $w_2^{n/2}$ in $\bar A(G)$. This one number is all that we still need. In the same way, $c(K)$ is defined for every graph $K$ with an even number of vertices.

**What the deck offers.** For each vertex $v$, let $d(v)$ be the coefficient of $w_1w_2^{(n-2)/2}$ in $\bar A(G-v)$, which can be read from the deck. Taking the terms without $w_1$ in the derivative formula for $G-v$ gives

$$d(v)=\sum_{x\ne v}c(G-v-x).$$

**Theorem.** Let $G$ be unicyclic with $n$ even. If $G$ is not a cycle, then $c(G)=\min_v d(v)$. If $G=C_n$, then every $d(v)=n/2$. The two cases can be told apart from the deck, so the deck determines $\bar A(G)$.

**The plan.** Step 1 shows that $c$ can take very few values. Steps 2 and 3 show that $c(G)$ is the smallest of the numbers $d(v)$ when $G$ is not a cycle. Step 4 shows how to recognize a cycle from its deck.

**Step 1: the possible values of $c$.** In $M(K;\mathbf w)$ the coefficient without $w_1$ is the number of perfect matchings of $K$. So if $K$ has no even cycle, $c(K)$ is that number. If $K$ has one cycle $Z$, of even length $g$, then by the formula above

$$c(K)=(\text{perfect matchings of }K)+2t_{g-1}\cdot(\text{perfect matchings of }K-Z).$$

We also use that a graph without cycles has at most one perfect matching. The reason is that two different ones would differ along an even cycle.

Write $s_g=2+2t_{g-1}$ for even $g\ge4$.

Claim: if a graph $K$ of even order has at most one cycle, then $c(K)\in\lbrace 0,1\rbrace$ or $c(K)=s_g$, where $g$ is the length of its cycle. Also $c(K)\gt 0$ exactly when $K$ has a perfect matching.

- Suppose $K$ has an even cycle $Z$ and $K-Z$ has a perfect matching. Every tree attached to $Z$ then has an even number of vertices, and it is joined to $Z$ by a single edge. A perfect matching of $K$ cannot use that edge, because it would leave an odd number of vertices in the tree. So a perfect matching of $K$ consists of one of the 2 perfect matchings of $Z$ and the only perfect matching of $K-Z$. This gives exactly 2 of them, and $c(K)=2+2t_{g-1}=s_g$.
- In all other cases $c(K)$ is the number of perfect matchings of $K$. Two different ones would differ along an even cycle, which must be the only cycle $Z$, and then $K-Z$ would have a perfect matching. So the number is 0 or 1.

Claim: $1\lt s_g\lt 3$ and $s_g\ne2$. Since $s_g=2+2t_{g-1}$, this says that $0\lt |t_N|\lt \frac12$ for odd $N\ge3$. Comparing coefficients in $\tanh'=1-\tanh^2$, for odd $N\ge3$ we have $Nt_N=-\sum t_it_{N-1-i}$ over odd $i$ with $1\le i\le N-2$. That is $(N-1)/2$ terms, all nonzero with the same sign. Each product is at most 1 in absolute value, so by induction $0\lt |t_N|\le\frac{N-1}{2N}\lt \frac12$.

So $c$ is never negative, and every nonzero value of $c$ is at least 1.

**Step 2: some $d(v)$ equals $c(G)$.** If $G$ is not a cycle, it has a leaf $u$, that is, a vertex with only one neighbor. Call the neighbor $v$. In $G-v$ the vertex $u$ has no neighbor left, so $G-v-x$ has no perfect matching and $c(G-v-x)=0$, unless $x=u$. Hence $d(v)=c(G-u-v)$. No cycle passes through $u$, so every perfect matching counted in $c(G)$ uses the edge $uv$, and $c(G)=c(G-u-v)=d(v)$.

**Step 3: no $d(v)$ is smaller than $c(G)$.** All the $c(G-v-x)$ are nonnegative, so this is clear if $c(G)=0$. Otherwise $G$ has a perfect matching, and it is enough to find one or more $x$ for which $c(G-v-x)$ is large enough.

- If $c(G)=1$: let $x$ be the partner of $v$ in a perfect matching, that is, the vertex it is matched to. Then $G-v-x$ has a perfect matching, so $d(v)\ge c(G-v-x)\ge1$.
- If $c(G)=s_g$ and $v$ is not on the cycle $Z$: let $x$ be the partner of $v$ in the perfect matching of $G-Z$. Then $G-v-x$ still contains $Z$, and $G-v-x-Z$ has a perfect matching. So $c(G-v-x)=s_g$ and $d(v)\ge s_g$.
- If $c(G)=s_g$ and $v$ is on $Z$: number the path $Z-v$ as $1,\dots,g-1$. Taking $x$ to be any of the $g/2$ odd-numbered vertices splits the rest of the path into pieces with an even number of vertices, so $G-v-x$ has a perfect matching. Each of these $x$ adds at least 1 to $d(v)$. Hence $d(v)\ge g/2$. For $g\ge6$ this is at least $3\gt s_g$. For $g=4$ it is $2\gt \frac43=s_4$.

**Step 4: cycles.** If $G=C_n$, removing any vertex leaves the path on $n-1$ vertices. Its odd-numbered vertices are the $n/2$ vertices whose removal leaves a perfect matching, and that matching is unique, so $d(v)=n/2$. If $G$ is not a cycle, $\min_vd(v)=c(G)$ is 0, 1, or a number strictly between 1 and 3 other than 2. For even $n\ge4$, $n/2$ is an integer that is at least 2, so it is never one of these values. So the deck shows whether $G=C_n$: this is the case exactly when $\min_vd(v)=n/2$. If it is, then $c(G)=s_n$. If not, then $c(G)=\min_vd(v)$. $\blacksquare$

## Remark 6.7: a determinant, but not a canonical one

The question in the paper is whether $\bar A(G;\mathbf w)=\det(w_1I_n+sX)$ for some real skew-symmetric matrix $X=X(G)$ that is *supported on the edges* of $G$ (its entry $X_{uv}$ is 0 unless $uv$ is an edge) and *canonically attached* to $G$. The answer depends on whether we insist on the word "canonically".

**Without "canonically".** For any graph $G$, a real skew-symmetric $X$ supported on edges of $G$ with $\bar A(G;\mathbf w)=\det(w_1I_n+sX)$ exists if and only if $\bar A(G;x,-1)$ has only real roots.

- *Only if:* this is the paper's own argument. Put $w_1=x$ and $w_2=-1$, so $s=i$. The matrix $iX$ is Hermitian, so its eigenvalues are real, and they give the roots of $\det(xI_n+iX)$.
- *If:* write $\bar A=\sum_ka_kw_1^{n-2k}w_2^k$ and let $r$ be the largest $k$ with $a_k\ne0$. Real roots give $\bar A(G;x,-1)=x^{n-2r}\prod_{j=1}^r(x^2-\mu_j^2)$ with $\mu_j\gt 0$. Since $a_r\ne0$, some disjoint edges and even cycles of $G$ cover exactly $2r$ vertices. Even cycles have perfect matchings, so $G$ has a matching with $r$ edges $e_1,\dots,e_r$. Let $X$ have entries $\pm\mu_j$ on $e_j$ and 0 elsewhere. Then $\det(w_1I_n+sX)=w_1^{n-2r}\prod_j(w_1^2+w_2\mu_j^2)=\bar A(G;\mathbf w)$.

So if Conjecture 6.6 holds, such an $X$ always exists, and it can be supported on a matching. The remark says the converse "need not hold". Without "canonically", it does hold.

**With "canonically".** This $X$ depends on choosing a matching. A canonical choice should not depend on such choices. Take "canonically attached" to mean at least this: every symmetry (*automorphism*) of $G$ keeps $X(G)$ the same, up to the signs of its entries. Then no such $X$ exists for any even cycle.

*Proof.* Every edge of $C_n$ can be moved to every other by an automorphism, so the entries of $X$ on the edges all have the same absolute value $a$. Now compare two coefficients.

- The coefficient of $w_1^{n-2}w_2$ in the determinant is the sum of $X_{uv}^2$ over the edges $uv$, which is $na^2$. In $\bar A(C_n)$ it is the number of edges, $n$. So $a=1$.
- The coefficient of $w_2^{n/2}$ in the determinant is $\det X$, which is the square of the Pfaffian of $X$. The Pfaffian is a sum with one term for each perfect matching. Here there are two, and each term is $\pm1$, so the square is 0 or 4. But in $\bar A(C_n)$ this coefficient is $s_n$, which lies strictly between 1 and 3. For $C_4$ it is $\frac43$. $\blacksquare$

## Checks

**Lean** is a program that checks proofs step by step. [`AveragedMatching.lean`](AveragedMatching.lean) proves these statements directly from the definition of $\bar A$ as an average over all labellings:

- `deck_determines_avg`: Remark 6.10, for all unicyclic graphs;
- `no_canonical_matrix_even`: Remark 6.7 fails for every cycle of even length $n\ge4$, under the meaning of "canonically" given above (`no_canonical_matrix` is a separate proof for the 4-cycle);
- `realRooted_iff`: the equivalence with Conjecture 6.6, for every graph.

The file uses no `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). It works at $w_2=1$, which loses nothing because $\bar A$ is homogeneous when $w_2$ is given degree 2. With [Lean](https://lean-lang.org/) installed:

```sh
lake exe cache get
lake build
```

**What this takes from the paper.** The written proofs above use two results of the preprint, which has not been peer reviewed as far as we know: Theorem 6.3 and the derivative formula of Remark 6.10. The Lean proofs assume neither. The derivative formula is proved there (`derivative_avg`), and Theorem 6.3 is avoided, so the answers on this page do not depend on it. Theorem 6.3 itself is not proved in Lean. Claude read its proof and found no error, and tested it by computer as described below.

**Computation.** The following was recomputed in exact arithmetic, with [`check.py`](check.py) unless another file is named, and all of it passes:

- $\bar A$ straight from its definition, averaging over all labellings, against the formula of Theorem 6.3 on small unicyclic graphs;
- the same comparison for every graph with at most 7 vertices, up to isomorphism, and for 20 graphs with 8 vertices ([`check63.py`](check63.py));
- $c(G)=\min_vd(v)$ on every unicyclic graph with 4, 6 or 8 vertices that is not a cycle.

A faster floating-point version of the last check, not included here, found no exception among unicyclic graphs with up to 14 vertices.

## Is this new?

On December 23, 2026, no answer to either question turned up in a web search or in searches of arXiv, Zenodo and GitHub for the paper, its number or its author. The paper was six days old. That search was not exhaustive.
