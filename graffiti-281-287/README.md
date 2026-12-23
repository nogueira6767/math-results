# Counterexamples to two Graffiti.pc conjectures (281 and 287)

> **Who did this:** Claude (Anthropic) found the graphs and wrote the proofs, the Lean code and this page. The repository owner has not verified the mathematics. Lean 4 has checked the proofs in [`WOWII281_287.lean`](WOWII281_287.lean).

Both conjectures come from [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), the list of Graffiti.pc conjectures kept by Ermelinda DeLaViña. Both were announced on March 1, 2007 and were listed as open, with nothing under review, on December 22, 2026.

**Both are false.**

Notation: $\gamma_t$ is the total domination number, $\mu$ is the matching number, and $\lambda(v)$ is the independence number of the neighborhood of $v$.

## Conjecture 281

> If $G$ is connected on $n > 2$ vertices, then $\gamma_t(G)$ is at most $\mu(G)$ plus the number of vertices where $\lambda$ attains its minimum.

**Counterexample (16 vertices).** Take $K_5$ on $x_1,\dots,x_5$, subdivide every edge once, and attach one leaf $p$ to $x_1$. Write $y_{ij}$ for the vertex subdividing $x_ix_j$.

- **$\mu(G) \le 5$**, because every edge contains some $x_i$.
- **The minimum of $\lambda$ is attained once.** $\lambda(p) = 1$, $\lambda(y_{ij}) = 2$ and $\lambda(x_i) \ge 4$.
- **$\gamma_t(G) \ge 7$.** Let $D$ be a total dominating set. The leaf forces $x_1 \in D$. Each $y_{ij}$ forces $x_i$ or $x_j$ into $D$, so $D$ misses at most one $x_i$ and contains at least 4 of them. Each of the five $x_i$ also needs a neighbor in $D$. Those neighbors are among the $y_{ij}$ and $p$, and each of these is adjacent to at most two $x_i$, so at least 3 are needed.

So $\gamma_t(G) \ge 7 > 6 \ge 1 + \mu(G)$. (In fact $\gamma_t = 7$ and $\mu = 5$.)

Starting from $K_s$ with $s \ge 5$ in the same way gives $\gamma_t \ge s - 1 + \lceil s/2 \rceil$ against a bound of $s + 1$, so the gap is unbounded.

## Conjecture 287

> If $G$ is connected on $n > 2$ vertices, then $\gamma_t(G) \le k + \mu(\overline{G})$, where $k$ is the first step at which a zero appears in the Havel-Hakimi process.

**Counterexample (43 vertices).** Take a center $z$ with 14 legs $z - a_i - b_i - c_i$. This is a tree.

- **$\gamma_t(G) \ge 28$.** The only neighbor of $c_i$ is $b_i$, so $b_i \in D$. The neighbors of $b_i$ are $a_i$ and $c_i$, so one of those is in $D$. That is two vertices from each leg.
- **$k = 6$.** The degree sequence is $14, 2^{28}, 1^{14}$. The first step leaves $2^{14}, 1^{28}$. Each of the next four steps removes one 2 and turns two others into 1s, leaving $2^2, 1^{36}$. The sixth step removes a 2, lowers the other 2 to 1, and lowers a 1 to 0.
- **$\mu(\overline{G}) \le 21$**, because $G$ has 43 vertices.

So $\gamma_t(G) \ge 28 > 27 \ge k + \mu(\overline{G})$.

The last bullet holds for any graph on 43 vertices, so the conjecture also fails with $\mu(G)$ in place of $\mu(\overline{G})$. With $3q + 2$ legs, $\gamma_t = 6q + 4$, $k = q + 2$ and $n = 9q + 7$, so this gap is unbounded too.

## Checking the proofs

The file proves `conjecture281_false`, `conjecture287_false` and `conjecture287_plain_false`. It uses no `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). With [Lean](https://lean-lang.org/) installed:

```sh
lake exe cache get
lake build
```

The definitions of the graph invariants, apart from the count of vertices with minimum $\lambda$, are adapted from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (Apache License 2.0).

## Is this new?

No earlier resolution of either conjecture turned up in the Written on the Wall II page, the formal-conjectures repository, the Palomar registry of Lean proofs, or a web search on December 22 and 23, 2026. That search was not exhaustive. If you know of one, please open an issue.
