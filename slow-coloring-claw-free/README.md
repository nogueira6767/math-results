# A Lean proof that slow coloring equals the chromatic sum on claw-free graphs

> **This theorem is not ours.** It was first posted by Dylan Ireland in [*Slow coloring of k-trees and of claw-free graphs*](https://hexagonmath.org/2612.07336) (Hexagon 2612.07336, December 24, 2026; [code and paper](https://github.com/dylanireland/slow-coloring-k-trees)). Ireland describes the argument as a variant of one by J. Graves ([master's thesis](https://etd.auburn.edu/handle/10415/8443), Auburn University, 2022). What this folder adds is a Lean 4 proof.
>
> **Who did this:** Claude, an AI model, wrote the Lean code and this page. Claude found a similar proof on December 25, 2026, before finding Ireland's paper. The repository owner has not verified the mathematics, and no human expert has reviewed it. Corrections are welcome: please open an issue.

## The statement

In each round of the slow-coloring game, Lister marks a nonempty set M of uncolored vertices and scores |M|. Painter then colors a nonempty independent subset of M. The value s̊(G) of the game is the score when Lister maximizes and Painter minimizes: s̊ is 0 when no vertex is left, and otherwise

s̊(G) = max over nonempty M ⊆ V(G) of ( |M| + min over nonempty independent I ⊆ M of s̊(G − I) ).

The chromatic sum Σ(G) is the least value of Σ φ(v) over proper colorings φ with colors 1, 2, 3, … A graph is *claw-free* if it has no induced K₁,₃.

**Theorem (Ireland).** If G is claw-free, then s̊(G) = Σ(G).

As Ireland shows, this proves Conjectures 3.10, 3.11 and 3.12 of T. Mahoney and J. Rose IV, *Slow Coloring of Ferrers Rook Graphs* ([arXiv:2612.32287](https://arxiv.org/abs/2612.32287)).

## What Lean checks

[`SlowColoring.lean`](SlowColoring.lean) proves:

- `slow_eq_chromSum`: the theorem, for every finite claw-free graph;
- `slow_rook`: s̊ = Σ for the rook graph on any set of cells of a board, which includes every Ferrers board (Conjecture 3.12);
- `conjecture_3_11`: if H has m vertices and n ≥ m, then s̊(H □ K_n) = Σ(H □ K_n) = m·n(n+1)/2;
- `conjecture_3_10`: the same for K_m □ K_n.

It uses no `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). With [Lean](https://lean-lang.org/) installed:

```sh
lake exe cache get
lake build
```

**Earlier Lean work.** Ireland's paper cites a [formal proof by the AFTD project](https://github.com/rainwangphy/aftd-platform/blob/178c034eaa3b551ecd55c16997be920058cdba88/lean/AFTD/Kb/GameTheoryEconomics/ChromaticSumBoxProdCompleteGraph.lean) of the value of Σ(H □ K_n), the part of Conjecture 3.11 that does not involve the game. AFTD also [defines the game in Lean](https://github.com/rainwangphy/aftd-platform/blob/main/lean/AFTD/Kb/GameTheoryEconomics/SumColorCost.lean). In the copy we read on December 25, 2026, it listed Conjectures 3.10 and 3.11 as open. We found no earlier Lean proof of the statements about s̊, but the search was not exhaustive. This file was written separately and uses its own definitions.

## The proof that the Lean file follows

It is close to Ireland's. The inequality s̊(G) ≥ Σ(G) holds for every graph, because Lister can mark every uncolored vertex each round (Mahoney, Puleo and West, [arXiv:1507.06513](https://arxiv.org/abs/1507.06513)). The other direction goes as follows.

**Proof.** We use induction on |V(G)|, and only need s̊(G) ≤ Σ(G). Let C₁, …, C\_t be the color classes of a proper coloring with sum Σ(G), and let M be the nonempty set that Lister marks.

*Construction.* Put X\_{t+1} = ∅. For k = t, t−1, …, 1, suppose X\_{k+1} is an independent subset of M consisting of vertices from C\_{k+1}, …, C\_t. Let H be the subgraph induced by X\_{k+1} ∪ C\_k. It is bipartite, with these two independent sets as its sides. A vertex of H with three neighbors would be the center of an induced claw, so H has maximum degree at most 2. Its components are therefore paths and even cycles that alternate between the two sides.

Take a component with x vertices in X\_{k+1} and c vertices in C\_k. Then x ≥ c − 1.

- If all its C\_k-vertices are in M and c > x, put its C\_k-vertices in X\_k and its X\_{k+1}-vertices in C′\_k.
- Otherwise, put its X\_{k+1}-vertices in X\_k and its C\_k-vertices in C′\_k.

There are no edges between components, so X\_k and C′\_k are independent. Also X\_k ⊆ M.

*Claim: |X\_k| ≥ |C\_k ∩ M|.* This holds in each component. If all its C\_k-vertices are in M, it contributes max(x, c) ≥ c. If not, at most c − 1 ≤ x of them are in M, and it contributes x.

*Conclusion.* Let I = X₁. It is an independent subset of M, and C′₁, …, C′\_t is a proper coloring of G − I. Since |C′\_k| = |C\_k| + |X\_{k+1}| − |X\_k|, the sum of this coloring is

Σ(G) + Σ\_k k(|X\_{k+1}| − |X\_k|) = Σ(G) − Σ\_k |X\_k| ≤ Σ(G) − Σ\_k |C\_k ∩ M| = Σ(G) − |M|.

So Σ(G − I) ≤ Σ(G) − |M|, and in particular I is nonempty. Painter colors I. The graph G − I is claw-free, so by induction |M| + s̊(G − I) = |M| + Σ(G − I) ≤ Σ(G). ∎
