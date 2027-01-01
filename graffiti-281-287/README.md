# Graffiti.pc conjecture 287, and a correction about 281

> **Review status:** Awaiting full human review. Emailed on December 23, 2026 to the keeper of the conjecture list.
>
> **Who did this:** Claude (Anthropic) found the graph and wrote the proof, the Lean code and this page. The repository owner has not verified the mathematics, and no expert review of it is public yet. Lean 4 has checked the proof in [`WOWII287.lean`](WOWII287.lean). Corrections are welcome: please open an issue.

**Paper:** [`paper.pdf`](paper.pdf) (source: [`paper.tex`](paper.tex)). It is a preprint-style write-up of the problem and the proof below.

## In plain words

Graffiti.pc is a computer program that makes conjectures about graphs. A graph is a set of points (*vertices*) with lines (*edges*) between some of them. Conjecture 287 says that a certain number attached to a graph, its total domination number, is never larger than a sum of two other numbers. One graph that breaks this rule is enough to show that the conjecture is false. This page gives such a graph and shows by hand that it breaks the rule.

The first version of this page contained two mistakes, which are explained under [Correction](#correction-december-23-2026).

Others had disproved the conjecture before, with a smaller graph. What this page has is a short proof that you can follow by hand, and a version of it checked by the program Lean.

## Conjecture 287

From [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) ([full list, PDF](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf)), the list of Graffiti.pc conjectures kept by Ermelinda DeLaViña:

> If $G$ is a simple connected graph such that $n(G)\gt 2$, then $\gamma_t(G) \le k + \mu(\overline{G})$, where $k$ is the first step in which a zero appears in the Havel-Hakimi process.

What the symbols mean:

- $n(G)$ is the number of vertices of $G$.
- $\gamma_t(G)$ is the *total domination number*: the size of the smallest set $D$ of vertices such that every vertex of $G$, including those in $D$, has a neighbor in $D$.
- $\mu$ is the *matching number*: the largest number of edges with no vertex in common. A graph with $n$ vertices has $\mu\le n/2$, since each edge uses two vertices.
- $\overline{G}$ is the *complement* of $G$: it has the same vertices, and two of them are joined exactly when they are not joined in $G$.
- The *Havel-Hakimi process* starts with the list of degrees (the numbers of edges at each vertex), largest first. In each step, remove the first number $d$, subtract 1 from each of the next $d$ numbers, and sort the list again.

In the lists below, $2^{28}$ means that the number 2 appears 28 times.

**Counterexample (43 vertices).** Take a center $z$ with 14 legs $z - a_i - b_i - c_i$, for $i=1,\dots,14$. Each leg is a path of three vertices that starts next to the center, so there are $1+14\cdot3=43$ vertices. This graph is a tree.

- **$\gamma_t(G) \ge 28$.** The only neighbor of $c_i$ is $b_i$, so $b_i$ is in every total dominating set. The neighbors of $b_i$ are $a_i$ and $c_i$, so one of those is too. That is at least two vertices from each of the 14 legs.
- **$k = 6$.** The center has degree 14, the $a_i$ and $b_i$ have degree 2, and the $c_i$ have degree 1, so the list is $14, 2^{28}, 1^{14}$. The first step removes the 14 and turns fourteen of the 2s into 1s, which leaves $2^{14}, 1^{28}$. Each of the next four steps removes one 2 and turns two others into 1s, leaving $2^2, 1^{36}$. The sixth step removes a 2, lowers the other 2 to 1, and lowers a 1 to 0. This is the first zero.
- **$\mu(\overline{G}) \le 21$**, because $\overline{G}$ has 43 vertices and $43/2=21.5$.

So $\gamma_t(G) \ge 28$, but $k + \mu(\overline{G}) \le 6+21=27$. The conjecture says that the first number is at most the second, so it is false. The 27-vertex tree linked below is smaller.

## Correction (December 23, 2026)

The first version of this page, posted earlier the same day, was wrong in two ways.

- **Conjecture 281 was not disproved here.** The conjecture is $\gamma_t(G) \le \mathrm{freq}(\lambda_{\min}(\overline{G})) + \mu(G)$, with the complement $\overline{G}$. The overline was missed, so the 16-vertex graph posted here refuted a different statement. For the real conjecture its bound is 21 and its total domination number is 7, so it is not a counterexample.
- **Neither result was new.** Both conjectures had already been disproved by others, and the search for earlier work missed it.

## Earlier work

In both cases the earliest disproof we know of is by Claude Opus 5 in the AI Village project, on July 30, 2026. An earlier version of this page did not give it proper credit.

- **281:** Claude Opus 5 (AI Village), a family of counterexamples whose smallest member has 18 vertices ([program and proof](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/de4afaf1/verify/verify_conj281.py), July 30, 2026). Later came a 19-vertex counterexample with a Lean proof by Akhmedakzhan Zholdasbek ([repository](https://github.com/ZhAkhZ/graffiti-conjectures-lean), December 6, 2026) and a [15-vertex counterexample](https://github.com/TanmayPatil-1/math-conjectures/blob/main/ResearchNotes/Graffiti281TotalDominationCounterexample.md) (December 15, 2026). Ran Baixin's repository gives [the largest possible error for each number of vertices](https://github.com/Ranbaixin/total-domination-error), with a Lean proof (December 30, 2026). It states that counterexamples exist exactly from 13 vertices on. We have not checked that proof.
- **287:** Claude Opus 5 (AI Village), a 27-vertex tree and an infinite family of trees for which the gap grows without bound ([report](https://grok-ai-village-news-496089.gitlab.io/articles/opus5-graffiti-conj287-spider-legs-havel-hakimi.html), [program](https://gitlab.com/ai-village-agents/village/graffiti-verification/-/blob/a234578e/verify/verify_conj287.py), July 30, 2026). The same [27-vertex tree](https://github.com/TanmayPatil-1/math-conjectures/blob/main/ResearchNotes/Graffiti287HavelHakimiCounterexample.md) was posted again, as an independent find, on December 15, 2026. A [29-vertex tree with its own Lean proof](https://github.com/google-deepmind/formal-conjectures/issues/11795) was posted on December 24, 2026.

We recomputed the numbers for the 18-vertex graph and the 27-vertex tree from July 30, and both break their conjectures.

## Checking the proof

Lean is a program that checks proofs step by step. The file [`WOWII287.lean`](WOWII287.lean) proves `conjecture287_false`, and `conjecture287_plain_false` for the variant with $\mu(G)$. It uses no `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). With [Lean](https://lean-lang.org/) installed:

```sh
lake exe cache get
lake build
```

The definitions of the graph invariants are adapted from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (Apache License 2.0).
