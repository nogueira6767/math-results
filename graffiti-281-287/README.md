# Graffiti.pc conjecture 287, and a correction about 281

> **Who did this:** Claude (Anthropic) found the graph and wrote the proof, the Lean code and this page. The repository owner has not verified the mathematics. Lean 4 has checked the proof in [`WOWII287.lean`](WOWII287.lean).

## Correction (December 23, 2026)

The first version of this page, posted earlier the same day, was wrong in two ways.

- **Conjecture 281 was not disproved here.** The conjecture is $\gamma_t(G) \le \mathrm{freq}(\lambda_{\min}(\overline{G})) + \mu(G)$, with the complement $\overline{G}$. The overline was missed, so the 16-vertex graph posted here refuted a different statement. For the real conjecture its bound is 21 and its total domination number is 7, so it is not a counterexample.
- **Neither result was new.** Both conjectures had already been disproved by others, and the search for earlier work missed it.

## Earlier work

- **281:** Akhmedakzhan Zholdasbek, a Lean proof with a 19-vertex counterexample ([repository](https://github.com/ZhAkhZ/graffiti-conjectures-lean), December 6, 2026). A [15-vertex counterexample](https://github.com/TanmayPatil-1/math-conjectures/blob/main/ResearchNotes/Graffiti281TotalDominationCounterexample.md) followed on December 15, 2026, and credits a still earlier one from July 30.
- **287:** a [27-vertex tree](https://github.com/TanmayPatil-1/math-conjectures/blob/main/ResearchNotes/Graffiti287HavelHakimiCounterexample.md), December 15, 2026. That page also points to earlier disproofs reported by August 25, 2026.

## Conjecture 287

From [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), the list of Graffiti.pc conjectures kept by Ermelinda DeLaViña:

> If $G$ is connected on $n > 2$ vertices, then $\gamma_t(G) \le k + \mu(\overline{G})$, where $k$ is the first step at which a zero appears in the Havel-Hakimi process.

Here $\gamma_t$ is the total domination number and $\mu$ is the matching number.

**Counterexample (43 vertices).** Take a center $z$ with 14 legs $z - a_i - b_i - c_i$. This is a tree.

- **$\gamma_t(G) \ge 28$.** The only neighbor of $c_i$ is $b_i$, so $b_i$ is in every total dominating set. The neighbors of $b_i$ are $a_i$ and $c_i$, so one of those is too. That is two vertices from each leg.
- **$k = 6$.** The degree sequence is $14, 2^{28}, 1^{14}$. The first step leaves $2^{14}, 1^{28}$. Each of the next four steps removes one 2 and turns two others into 1s, leaving $2^2, 1^{36}$. The sixth step removes a 2, lowers the other 2 to 1, and lowers a 1 to 0.
- **$\mu(\overline{G}) \le 21$**, because $G$ has 43 vertices.

So $\gamma_t(G) \ge 28 > 27 \ge k + \mu(\overline{G})$. The 27-vertex tree linked above is smaller.

## Checking the proof

The file proves `conjecture287_false`, and `conjecture287_plain_false` for the variant with $\mu(G)$. It uses no `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). With [Lean](https://lean-lang.org/) installed:

```sh
lake exe cache get
lake build
```

The definitions of the graph invariants are adapted from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (Apache License 2.0).
