# Subcubic spanning trees with a prescribed odd-degree set: the Ore-type condition suffices

> **Who did this:** Claude, an AI model, found the answer and wrote the proofs, the Lean code and this page. The repository owner has not verified the mathematics, and no human expert has reviewed it. Lean 4 has checked the theorem; see [Checks](#checks). Corrections are welcome: please open an issue.

This answers Question 4.2 of T. Wang and B. Wu, *Subcubic spanning trees with a prescribed set of odd-degree vertices* ([arXiv:2612.41223v1](https://arxiv.org/abs/2612.41223v1), December 24, 2026). **The answer is yes.**

## Theorem

Let G have order n ≥ 2, and suppose d(x) + d(y) ≥ n + 1 for all distinct **nonadjacent** x, y. Then for every nonempty S ⊆ V(G) of even size, G has a spanning tree T with d_T(v) ∈ {1, 3} for v ∈ S and d_T(v) = 2 for v ∉ S.

Wang and Wu prove this under the extra assumption that the inequality also holds for adjacent pairs inside S. In particular, they already cover the case where S is independent. Question 4.2 asks whether the extra assumption can be dropped.

## What is used from the paper

Let W = V(G) \ S. A tree T ⊆ G is *admissible* if it has at least two vertices, contains W, and has the required degree at each of its vertices. Write R = V(G) \ V(T), r = |R|, and let L and C be the vertices of T-degree 1 and 3. Then R, L, C partition S, |L| = |C| + 2, and r is even.

1. **An admissible tree exists** (their Proposition 2.4). As the authors note, for n ≥ 3 this uses the degree condition on nonadjacent pairs only. For n = 2, G = K₂ and there is nothing to prove.
2. **A consequence of their Lemma 3.1.** If r ≥ 2 and no admissible tree has vertex set V(T) plus two vertices of R, then every leaf of T has at most one neighbor in R, and every vertex of R has a neighbor in L. This too uses only nonadjacent pairs.

The lemma below replaces the rest of their Section 3.

## Key lemma

Let G satisfy the condition of the theorem. Let T be admissible, let y ≠ z be in R, and let every leaf of T have at most one neighbor in R. Let a, b ∈ L with az, by ∈ E(G). Then there is an admissible tree on V(T) ∪ {y, z}.

It does not matter whether yz is an edge.

**Proof.** By the assumption on leaves, a ≠ b, and ay and bz are not edges. Suppose no such tree exists. Let A, B, Y, Z be the sets of neighbors of a, b, y, z in V(T). Then a ∉ Y, b ∉ Z, and no leaf lies in both Y and Z.

**(E1)** *Root T at a. If the parent p of x is in Y, then x ∉ A.* Otherwise p ≠ a, and T − px + ax + py + az is an admissible tree on V(T) ∪ {y, z}: a gets degree 3, y and z are leaves, and no other degree changes. In the same way, with T rooted at b, if the parent of x is in Z then x ∉ B.

**(E2)** Let c ∈ C.

- *a and b lie in the same component of T − c.* Then c has the same children u, v in both rootings. It is impossible that u ∈ A and v ∈ B, since T − cu − cv + au + bv + az + by would be admissible: c becomes a leaf, and a and b get degree 3. By symmetry, it is impossible that v ∈ A and u ∈ B.
- *a and b lie in different components of T − c.* Let u and v be the neighbors of c towards a and b, and w the third neighbor (u = a or v = b is allowed). The children of c are v, w when rooted at a, and u, w when rooted at b. It is impossible that w ∈ A and u ∈ B, since T − cu − cw + aw + bu + az + by would be admissible: aw joins the parts containing a and w, bu joins the parts containing b and u, and c becomes a leaf. By symmetry, it is impossible that w ∈ B and v ∈ A.

**Counting.** For p ∈ V(T), let m(p) be the number of children x of p with x ∉ A when T is rooted at a, plus the number of children x of p with x ∉ B when T is rooted at b. Write [·] for 1 if the statement holds and 0 if not.

- If p ∈ W, then p has one child in each rooting, so m(p) ≥ [p ∈ Y] + [p ∈ Z] by (E1).
- If p ∈ C, then (E2) splits the four parent-child incidences at p into two pairs, each with at least one counted, so m(p) ≥ 2. Also m(p) ≥ 2[p ∈ Y] + 2[p ∈ Z] by (E1). Hence m(p) ≥ [p ∈ Y] + [p ∈ Z] + 1.
- If p ∈ L, then p is not in both Y and Z, so m(p) ≥ 0 ≥ [p ∈ Y] + [p ∈ Z] − 1.

Adding these up gives

Σ m(p) ≥ |Y| + |Z| + |C| − |L| = |Y| + |Z| − 2.

On the other hand, every vertex other than the root is a child exactly once in each rooting, so Σ m(p) = (|T| − 1 − |A|) + (|T| − 1 − |B|). Since ay is not an edge, d(a) + d(y) ≥ n + 1. Here d(a) = |A| + 1 and d(y) ≤ |Y| + r − 1, so |A| ≥ |T| + 1 − |Y|. In the same way |B| ≥ |T| + 1 − |Z|. Hence

Σ m(p) ≤ |Y| + |Z| − 4,

a contradiction. ∎

## Proof of the theorem

Let T be an admissible tree with as many vertices as possible, and suppose r > 0. Then r ≥ 2 because r is even. By the consequence of Lemma 3.1 above, every leaf has at most one neighbor in R and every vertex of R has a neighbor in L. Take any y ≠ z in R, with leaves b adjacent to y and a adjacent to z. The key lemma gives a larger admissible tree, a contradiction. So T spans G. ∎

## Checks

**Lean.** [`OddDegreeTrees.lean`](OddDegreeTrees.lean) proves the theorem above as `OddTree.main`, stated only with Mathlib's own definitions. It also proves that an admissible tree exists (`OddTree.exists_admissible`), so it does not rely on the paper for any step. For extending a tree it uses a different argument from the one on this page, so the key lemma above is not checked in Lean. It uses no `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). With [Lean](https://lean-lang.org/) installed:

```sh
lake exe cache get
lake build
```

**Computation.** [`search.cpp`](search.cpp) tests every graph that satisfies the condition with 3 to 10 vertices, and every S. It found no counterexample.

## Is this new?

On December 25, 2026, searches of the web, arXiv and GitHub found no earlier answer. The paper was one day old, and the search was not exhaustive. In particular, the preprint site Hexagon could not be searched directly. One [public project](https://github.com/LyLyTM/oddtree-lab) confirms the degree-sum condition by computer for n = 7.
