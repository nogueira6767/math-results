# A Lean proof that slow coloring equals the chromatic sum on claw-free graphs

> **Review status:** No human review yet.
>
> **This theorem is not ours.** It was first posted by Dylan Ireland in [*Slow coloring of k-trees and of claw-free graphs*](https://hexagonmath.org/2612.07336) (Hexagon 2612.07336, December 24, 2026; [code and paper](https://github.com/dylanireland/slow-coloring-k-trees)). Ireland describes the argument as a variant of one by J. Graves ([master's thesis](https://etd.auburn.edu/handle/10415/8443), Auburn University, 2022). What this folder adds is a Lean 4 proof.
>
> **Who did this:** Claude, an AI model, wrote the Lean code and this page. Claude found a similar proof on December 25, 2026, before finding Ireland's paper. The repository owner has not verified the mathematics, and no expert review of it is public yet. Corrections are welcome: please open an issue.

**Paper:** [`paper.pdf`](paper.pdf) (source: [`paper.tex`](paper.tex)). It is a preprint-style write-up of the problem and the proof below.

## In plain words

Two players, Lister and Painter, play on a graph, which is a set of points (*vertices*) with lines (*edges*) between some of them. In each round:

1. Lister marks some vertices that are not colored yet, at least one, and scores one point for each.
2. Painter colors some of the marked vertices, at least one, and no two of them may be joined by an edge.

The game ends when every vertex is colored. Lister wants a high score and Painter wants a low one. The *value* of the game is the score when both play as well as possible.

Lister has one simple strategy: always mark everything that is left. A vertex that Painter colors in round $k$ has then scored exactly $k$ points, so Painter's best answer is to choose a coloring in which the round numbers add up to as little as possible. That least total is called the *chromatic sum*. It is an ordinary coloring problem, with no game in it.

Lister can sometimes do better. In the *claw*, one center joined to three points that are not joined to each other, the chromatic sum is 5 but the value of the game is 6 (both numbers are from Ireland's paper). The theorem says that claws are the only thing that helps Lister. If no claw sits inside the graph, the simple strategy is the best one.

**Why it matters.** It replaces a game, which is hard to analyze, by a plain coloring problem for a large family of graphs. It also settles three conjectures from a December 2026 paper about graphs that come from chessboards.

## The statement

Some words first:

- A set of vertices is *independent* if no two of them are joined by an edge.
- A *proper coloring* gives each vertex a color so that joined vertices get different colors. Here the colors are the numbers $1,2,3,\dots$
- The *chromatic sum* $\Sigma(G)$ is the least possible total of the colors over all proper colorings of $G$.
- A graph is *claw-free* if no vertex has three neighbors that are pairwise not joined.

Write $V(G)$ for the set of vertices, $|M|$ for the size of a set $M$, and $G-I$ for the graph $G$ with the vertices of $I$ removed. The value $\mathring s(G)$ of the game is 0 when no vertex is left, and otherwise

$$\mathring s(G)=\max_{\emptyset\ne M\subseteq V(G)}\Big(|M|+\min_I\mathring s(G-I)\Big),$$

where $I$ runs over all nonempty independent subsets of $M$. Here $M$ is the set that Lister marks and $I$ is the set that Painter colors.

**Theorem (Ireland).** If $G$ is claw-free, then $\mathring s(G)=\Sigma(G)$.

As Ireland shows, this proves Conjectures 3.10, 3.11 and 3.12 of T. Mahoney and J. Rose IV, *Slow Coloring of Ferrers Rook Graphs* ([arXiv:2612.32287](https://arxiv.org/abs/2612.32287)).

The graphs in those conjectures come from boards. In a *rook graph* the vertices are cells of a board, and two cells are joined if they are in the same row or the same column. The full board with $m$ rows and $n$ columns gives the graph written $K_m\mathbin{\square}K_n$. A *Ferrers board* has rows that all start at the left edge and never get longer as you go down. Among any three neighbors of a cell, two are in the same row or the same column, so rook graphs are claw-free. More generally, $H\mathbin{\square}K_n$ is made of $n$ copies of a graph $H$, where all copies of the same vertex are joined to each other.

## What Lean checks

Lean is a program that checks proofs step by step.

[`SlowColoring.lean`](SlowColoring.lean) proves:

- `slow_eq_chromSum`: the theorem, for every finite claw-free graph;
- `slow_rook`: $\mathring s=\Sigma$ for the rook graph on any set of cells of a board, which includes every Ferrers board (Conjecture 3.12);
- `conjecture_3_11`: if $H$ has $m$ vertices and $n\ge m$, then $\mathring s(H\mathbin{\square}K_n)=\Sigma(H\mathbin{\square}K_n)=m\cdot\frac{n(n+1)}2$;
- `conjecture_3_10`: the same for $K_m\mathbin{\square}K_n$.

The facts used from earlier papers are proved in the same file: $\Sigma\le\mathring s$ (`chromSum_le_slow`), and that adding edges never lowers $\mathring s$ (`slow_mono`). So nothing is taken on trust from another paper.

The file uses no `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). With [Lean](https://lean-lang.org/) installed:

```sh
lake exe cache get
lake build
```

**Earlier Lean work.** Ireland's paper cites a [formal proof by the AFTD project](https://github.com/rainwangphy/aftd-platform/blob/178c034eaa3b551ecd55c16997be920058cdba88/lean/AFTD/Kb/GameTheoryEconomics/ChromaticSumBoxProdCompleteGraph.lean) of the value of $\Sigma(H\mathbin{\square}K_n)$, the part of Conjecture 3.11 that does not involve the game. AFTD also [defines the game in Lean](https://github.com/rainwangphy/aftd-platform/blob/main/lean/AFTD/Kb/GameTheoryEconomics/SumColorCost.lean). In the copy we read on December 25, 2026, it listed Conjectures 3.10 and 3.11 as open. We found no earlier Lean proof of the statements about $\mathring s$, but the search was not exhaustive. This file was written separately and uses its own definitions.

## The proof that the Lean file follows

It is close to Ireland's. There are two inequalities to show.

**The value is at least the chromatic sum.** This holds for every graph and was proved by Mahoney, Puleo and West ([arXiv:1507.06513](https://arxiv.org/abs/1507.06513)). Lister marks every uncolored vertex in each round, as explained above.

**The value is at most the chromatic sum.** This is where claw-free is used.

**The idea.** Fix a best coloring of $G$. Lister marks a set $M$ and scores $|M|$. We look for a set $I$ that Painter can color so that the rest of the graph has a coloring whose sum is smaller by at least $|M|$. Then Lister's gain in this round is paid for by the drop in the sum, and we can repeat the argument on what is left.

**The setup.** We use induction on the number of vertices. Let $C_1,\dots,C_t$ be the color classes of a proper coloring with sum $\Sigma(G)$, so $C_k$ is the set of vertices with color $k$. Let $M$ be the nonempty set that Lister marks.

We go through the classes from the top one, $C_t$, down to $C_1$, and carry along an independent set of marked vertices. Write $X_k$ for the set that we carry after dealing with $C_k$. At each class we may exchange some vertices: carried vertices are put down and get color $k$, and vertices of $C_k$ are picked up. Write $C_k'$ for the set of vertices that have color $k$ afterwards.

**One step.** Start with $X_{t+1}=\emptyset$. Suppose we arrive at $C_k$ carrying $X_{k+1}$, an independent subset of $M$ whose vertices come from $C_{k+1},\dots,C_t$. Let $H$ be the part of $G$ formed by the vertices of $X_{k+1}$ and $C_k$ and the edges between them.

Both $X_{k+1}$ and $C_k$ are independent, so every edge of $H$ goes from one to the other. If a vertex had three neighbors in $H$, those three would lie in the same independent set, and $G$ would contain a claw. So every vertex of $H$ has at most two neighbors in $H$. This means that each connected piece of $H$ is a path or a cycle whose vertices alternate between $X_{k+1}$ and $C_k$.

Take one piece, with $x$ vertices in $X_{k+1}$ and $c$ vertices in $C_k$. Because they alternate, $x\ge c-1$.

- **Exchange:** if all its vertices in $C_k$ are marked and $c\gt x$, pick up its vertices in $C_k$ (they go into $X_k$) and put down its vertices in $X_{k+1}$ (they go into $C_k'$).
- **Keep:** otherwise, go on carrying its vertices in $X_{k+1}$ (they go into $X_k$) and leave its vertices in $C_k$ where they are (they go into $C_k'$).

No edge joins two different pieces, so $X_k$ and $C_k'$ are again independent. Every vertex of $X_k$ is marked.

**Claim:** $|X_k|\ge|C_k\cap M|$. In words, we leave class $k$ carrying at least as many vertices as there were marked vertices in it. It is enough to check this in each piece.

- If all $c$ of its vertices in $C_k$ are marked, we carry on the larger of the two sides, so $\max(x,c)\ge c$ vertices.
- If not, at most $c-1$ of them are marked, and we carry on $x\ge c-1$ vertices.

**The new sum.** Let $I=X_1$ be the set that we still carry at the end. It is an independent subset of $M$. Every other vertex lies in exactly one of $C_1',\dots,C_t'$, so these sets give a proper coloring of $G-I$. In step $k$ the vertices of $C_k$ and $X_{k+1}$ are shared out between $C_k'$ and $X_k$, so

$$|C_k'|=|C_k|+|X_{k+1}|-|X_k|.$$

The sum of the new coloring is therefore

$$\Sigma(G)+\sum_kk\big(|X_{k+1}|-|X_k|\big)=\Sigma(G)-\sum_k|X_k|,$$

because $|X_k|$ is counted $k-1$ times with a plus sign and $k$ times with a minus sign. By the claim, this is at most

$$\Sigma(G)-\sum_k|C_k\cap M|=\Sigma(G)-|M|.$$

**The end.** So $\Sigma(G-I)\le\Sigma(G)-|M|$. In particular $I$ is not empty, since otherwise the sum would drop without removing a vertex. Painter colors $I$. The graph $G-I$ is still claw-free and has fewer vertices, so $\mathring s(G-I)=\Sigma(G-I)$ by induction. With this answer to $M$, the total score is

$$|M|+\mathring s(G-I)=|M|+\Sigma(G-I)\le\Sigma(G).$$

This works for every $M$ that Lister can mark, so $\mathring s(G)\le\Sigma(G)$. $\blacksquare$
