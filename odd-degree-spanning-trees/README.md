# Subcubic spanning trees with a prescribed odd-degree set: the Ore-type condition suffices

> **Review status:** Awaiting full human review. Emailed on December 25, 2026 to an author of the question.
>
> **Who did this:** Claude, an AI model, found the answer and wrote the proofs, the Lean code and this page. The repository owner has not verified the mathematics, and no expert review of it is public yet. Lean 4 has checked the theorem; see [Checks](#checks). Corrections are welcome: please open an issue.

**Paper:** [`paper.pdf`](paper.pdf) (source: [`paper.tex`](paper.tex)). It is a preprint-style write-up of the problem and the proof below.

This answers Question 4.2 of T. Wang and B. Wu, *Subcubic spanning trees with a prescribed set of odd-degree vertices* ([arXiv:2612.41223v1](https://arxiv.org/abs/2612.41223v1), December 24, 2026). **The answer is yes.**

## In plain words

A graph is a set of points (*vertices*) with lines (*edges*) between some of them. A *spanning tree* is a choice of edges that connects all the vertices without making any closed loop. The *degree* of a vertex is the number of edges at it.

Pick any even number of vertices, at least two. We want a spanning tree in which exactly the picked vertices have odd degree, and in which no vertex has a large degree. To be precise, each picked vertex should have degree 1 or 3, and every other vertex should have degree 2.

- If you pick two vertices, such a tree is a path that visits every vertex once, with the two picked vertices as its ends.
- If you pick all the vertices, it is a tree in which every vertex has degree 1 or 3.

This is not possible in every graph. The theorem says that it is always possible when the graph has enough edges, in this sense: whenever two vertices are not joined, their degrees add up to at least $n+1$, where $n$ is the number of vertices.

**Why it matters.** For two picked vertices this is a classical theorem of Ore. Wang and Wu extended it to any even number of picked vertices, but they also needed the degree condition for picked vertices that *are* joined. They asked whether that extra condition can be dropped. It can.

## Theorem

Notation: $d(x)$ is the degree of $x$ in the graph $G$, $d_T(x)$ is its degree in the tree $T$, and $V(G)$ is the set of vertices of $G$.

Let $G$ have order $n\ge2$, and suppose

$$d(x)+d(y)\ge n+1\quad\text{for all distinct nonadjacent }x,y.$$

Then for every nonempty $S\subseteq V(G)$ of even size, $G$ has a spanning tree $T$ with $d_T(v)\in\lbrace1,3\rbrace$ for $v\in S$ and $d_T(v)=2$ for $v\notin S$.

Wang and Wu prove this under the extra assumption that the inequality also holds for adjacent pairs inside $S$. In particular, they already cover the case where $S$ is independent. Question 4.2 asks whether the extra assumption can be dropped.

## The plan of the proof

We start with a tree that has the right degrees but may miss some vertices of $S$. If it misses any, we show that it can be rebuilt to take in two more. Repeating this gives a tree that misses nothing.

The starting tree comes from the paper. The new part is the rebuilding step, called the key lemma below. There we assume that no rebuilding works, and count the edges that are then missing from $G$. So many would be missing that the degree condition would fail.

## What is used from the paper

Let $W=V(G)\setminus S$. A tree $T\subseteq G$ is *admissible* if it has at least two vertices, contains $W$, and has the required degree at each of its vertices. Write $R=V(G)\setminus V(T)$ and $r=|R|$, and let $L$ and $C$ be the sets of vertices with degree 1 and 3 in $T$. So $R$ is the set of vertices that $T$ misses, $L$ is the set of leaves of $T$, and $C$ is the set of its branch vertices. A leaf always means a leaf of $T$.

Every vertex of $S$ is in exactly one of $R$, $L$ and $C$. Also $|L|=|C|+2$, because the degrees in a tree add up to twice the number of vertices minus 2. So $|L|+|C|$ is even, and since $|S|$ is even, $r$ is even too.

1. **An admissible tree exists** (their Proposition 2.4). As the authors note, for $n\ge3$ this uses the degree condition on nonadjacent pairs only. For $n=2$, $G=K_2$ and there is nothing to prove.
2. **A consequence of their Lemma 3.1.** If $r\ge2$ and no admissible tree has vertex set $V(T)$ plus two vertices of $R$, then every leaf of $T$ has at most one neighbor in $R$, and every vertex of $R$ has a neighbor in $L$. This too uses only nonadjacent pairs.

The lemma below replaces the rest of their Section 3.

## Key lemma

Let $G$ satisfy the condition of the theorem. Let $T$ be admissible, let $y\ne z$ be in $R$, and let every leaf of $T$ have at most one neighbor in $R$. Let $a,b\in L$ with $az,by\in E(G)$. Then there is an admissible tree on $V(T)\cup\lbrace y,z\rbrace$.

In words: $y$ and $z$ are two missed vertices, $a$ is a leaf of $T$ joined to $z$, and $b$ is a leaf of $T$ joined to $y$. Then $T$ can be rebuilt to include both $y$ and $z$.

It does not matter whether $yz$ is an edge.

**How to read the proof.** The tree $T-px+ax$ means $T$ with the edge $px$ removed and the edge $ax$ added. To *root* $T$ at $a$ means to hang the tree from $a$. Every other vertex $x$ then has a *parent*, which is the next vertex on the way from $x$ to $a$, and $x$ is a *child* of its parent. We root $T$ in two ways, at $a$ and at $b$.

Suppose $T$ cannot be rebuilt. Then (E1) and (E2) below say that certain edges are missing from $G$, because each of them would give a way to rebuild $T$. After that we count the missing edges in two ways and get a contradiction.

**Proof.** By the assumption on leaves, $a\ne b$, and $ay$ and $bz$ are not edges. Suppose no such tree exists. Let $A,B,Y,Z$ be the sets of neighbors of $a,b,y,z$ in $V(T)$. Then $a\notin Y$, $b\notin Z$, and no leaf lies in both $Y$ and $Z$.

**(E1)** Root $T$ at $a$. If the parent $p$ of $x$ is in $Y$, then $x\notin A$.

Otherwise $p\ne a$, and $T-px+ax+py+az$ is an admissible tree on $V(T)\cup\lbrace y,z\rbrace$: removing $px$ cuts off the part of $T$ below $x$, and $ax$ attaches it again. Now $a$ has degree 3, $y$ and $z$ are leaves, and no other degree changes. (The vertex $p$ loses $x$ and gains $y$, and $x$ loses $p$ and gains $a$.) In the same way, with $T$ rooted at $b$, if the parent of $x$ is in $Z$ then $x\notin B$.

**(E2)** Let $c\in C$. Here we use a different change: we remove two of the three edges of $T$ at $c$, so that $c$ becomes a leaf. There are two cases.

- **Case 1:** $a$ and $b$ lie in the same component of $T-c$. Then $c$ has the same children $u,v$ in both rootings. It is impossible that $u\in A$ and $v\in B$, since $T-cu-cv+au+bv+az+by$ would be admissible: $c$ becomes a leaf, and $a$ and $b$ get degree 3. By symmetry, it is impossible that $v\in A$ and $u\in B$.
- **Case 2:** $a$ and $b$ lie in different components of $T-c$. Let $u$ and $v$ be the neighbors of $c$ towards $a$ and $b$, and $w$ the third neighbor ($u=a$ or $v=b$ is allowed). The children of $c$ are $v,w$ when rooted at $a$, and $u,w$ when rooted at $b$. It is impossible that $w\in A$ and $u\in B$, since $T-cu-cw+aw+bu+az+by$ would be admissible: $aw$ joins the parts containing $a$ and $w$, $bu$ joins the parts containing $b$ and $u$, and $c$ becomes a leaf. By symmetry, it is impossible that $w\in B$ and $v\in A$.

**Counting.** We count parent-child pairs that must be missing. For $p\in V(T)$, let $m(p)$ be the number of children $x$ of $p$ with $x\notin A$ when $T$ is rooted at $a$, plus the number of children $x$ of $p$ with $x\notin B$ when $T$ is rooted at $b$. Write $[\cdots]$ for 1 if the statement in the brackets holds and 0 if not. We first bound $m(p)$ from below for each kind of vertex.

- If $p\in W$, then $p$ has one child in each rooting, so $m(p)\ge[p\in Y]+[p\in Z]$ by (E1).
- If $p\in C$, then (E2) splits the four parent-child incidences at $p$ into two pairs, each with at least one counted, so $m(p)\ge2$. Also $m(p)\ge2[p\in Y]+2[p\in Z]$ by (E1). Hence $m(p)\ge[p\in Y]+[p\in Z]+1$.
- If $p\in L$, then $p$ is not in both $Y$ and $Z$, so $m(p)\ge0\ge[p\in Y]+[p\in Z]-1$.

These are all the vertices of $T$. Adding up over $p$, and using $|L|=|C|+2$, gives

$$\sum_pm(p)\ge|Y|+|Z|+|C|-|L|=|Y|+|Z|-2.$$

Now we bound the same sum from above. Write $|T|$ for the number of vertices of $T$, so $|T|=n-r$. Every vertex other than the root is a child exactly once in each rooting, so

$$\sum_pm(p)=(|T|-1-|A|)+(|T|-1-|B|).$$

Since $ay$ is not an edge, $d(a)+d(y)\ge n+1$. Here $d(a)=|A|+1$, because $z$ is the only neighbor of $a$ in $R$. Also $d(y)\le|Y|+r-1$, because $y$ has at most $r-1$ neighbors in $R$. So $|A|\ge|T|+1-|Y|$. In the same way $|B|\ge|T|+1-|Z|$. Hence

$$\sum_pm(p)\le|Y|+|Z|-4,$$

which contradicts the lower bound $|Y|+|Z|-2$. $\blacksquare$

## Proof of the theorem

Let $T$ be an admissible tree with as many vertices as possible, and suppose $r\gt 0$. Then $r\ge2$ because $r$ is even. By the consequence of Lemma 3.1 above, every leaf has at most one neighbor in $R$ and every vertex of $R$ has a neighbor in $L$. Take any $y\ne z$ in $R$. Choose a leaf $b$ adjacent to $y$ and a leaf $a$ adjacent to $z$. The key lemma gives a larger admissible tree, a contradiction. So $r=0$, which means that $T$ contains every vertex of $G$. $\blacksquare$

## Checks

**Lean** is a program that checks proofs step by step. [`OddDegreeTrees.lean`](OddDegreeTrees.lean) proves the theorem above as `OddTree.main`, stated only with Mathlib's own definitions. It also proves that an admissible tree exists (`OddTree.exists_admissible`), so it does not rely on the paper for any step. Fact 2 above, the consequence of their Lemma 3.1, is proved separately as `OddTree.leaf_facts`, so both facts this page takes from the preprint are checked. For the theorem itself, the Lean file extends trees by a different argument from the one on this page, so the key lemma above is not checked in Lean. The file uses no `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). With [Lean](https://lean-lang.org/) installed:

```sh
lake exe cache get
lake build
```

**Computation.** [`search.cpp`](search.cpp) tests every graph that satisfies the condition with 3 to 10 vertices, and every $S$. It found no counterexample.

## Is this new?

On December 25, 2026, searches of the web, arXiv and GitHub found no earlier answer. The paper was one day old, and the search was not exhaustive. In particular, the preprint site Hexagon could not be searched directly. One [public project](https://github.com/LyLyTM/oddtree-lab) confirms the degree-sum condition by computer for $n=7$.
