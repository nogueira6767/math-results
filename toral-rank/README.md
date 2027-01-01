# The toral rank conjecture for small nilpotent Lie algebras

> **Review status:** Awaiting full human review. Emailed on December 23, 2026 to an author of the 1997 paper it builds on.
>
> **Who did this:** The arguments, code and text were produced by Claude (Anthropic). The repository owner has not verified the mathematics, and no expert review of it is public yet. Corrections are welcome: please open an issue.

**Paper:** [`trc-note.pdf`](trc-note.pdf) (source: [`trc-note.tex`](trc-note.tex))

## In plain words

A *Lie algebra* is a vector space with a product $[x,y]$, called the bracket, that obeys certain rules. It is *nilpotent* if taking brackets again and again always ends in zero. Its *center* $Z$ is the set of elements whose bracket with everything is zero.

Each Lie algebra $L$ has a *cohomology* $H^\ast(L)$. For this page it is enough to know that its total dimension is a whole number that measures how complicated $L$ is. The conjecture says that a large center forces a large cohomology: if the center has dimension $r$, then the cohomology has total dimension at least $2^r$.

*Example.* The Heisenberg algebra has a basis $x,y,z$ with $[x,y]=z$ and all other brackets of basis elements zero. Its center is spanned by $z$, so $r=1$. Its cohomology has total dimension $1+2+2+1=6$, which is at least $2^1$.

**Why it matters.** The conjecture comes from a question of Halperin in topology: if a torus (a product of circles) acts on a space so that only finitely many of its elements fix any given point, how complicated must the space be? For nilpotent Lie algebras it has been open since the 1980s. This note claims it for algebras of dimension at most 18, and for those whose center takes up all but at most 10 of the dimensions.

## What is claimed

Let $L$ be a finite-dimensional nilpotent Lie algebra over a field of characteristic 0, with center $Z$. The toral rank conjecture (Halperin) predicts

$$\dim H^*(L) \ge 2^{\dim Z}.$$

The note claims a proof when $\dim L/Z \le 10$ or $\dim L \le 18$. **It does not prove the full conjecture**, which remains open. For nilpotency class at most 3, these cases were already covered by an earlier preprint of Peng and Wu (see below), so what may be new is class 4 and higher.

It also claims that, for every nilpotent $L$, the inequality holds up to a constant factor depending only on $\dim L/Z$.

## What was known before

Cairns and Jessup ([*Comm. Algebra* 25, 1997](https://doi.org/10.1080/00927879708825863)) proved the conjecture when $\dim Z \le 5$, when $\dim L/Z \le 7$, when $\dim L/Z = 8$ and $\dim Z \le 7$, and when $\dim L \le 14$. This note builds on their method. The conjecture is also known for class 2 ([Deninger and Singhof, 1988](https://doi.org/10.24033/bsmf.2087)) and for split metabelian algebras ([Pouseele, 2006](https://doi.org/10.1007/s10711-005-9029-9)).

Two preprints by Qian Peng and Peiwei Wu, both dated December 13, 2026, overlap with this note:

- [*Halperin's Toral Rank Conjecture in Rank Four*](https://doi.org/10.5281/zenodo.25142216), Theorem 1.4, proves the inequality for nilpotency class at most 3 when $\dim Q/[Q,Q] \le 16$ (with $Q = L/Z$) or $\dim Z \le 120$. This contains the class 3 part of the claim above.
- [*The Toral Rank Conjecture for c-Symplectic Spaces through Dimension 16 and Rank 6*](https://doi.org/10.5281/zenodo.25132266) covers symplectic nilpotent Lie algebras over $\mathbb{Q}$ when $\dim L \le 16$ or $\dim Z \le 6$.

No earlier proof was found for the remaining cases in class 4 and higher, but the search was not exhaustive.

**Correction, December 23, 2026.** The first version of this page said that no later improvement of the Cairns and Jessup bounds had been found. That was wrong: it missed the two preprints above.

## The idea

1. **Start with something too big.** Combine the cohomology of $L/Z$ with that of $Z$. The result has dimension $2^{\dim Z}\cdot\dim H^\ast(L/Z)$, which is larger than needed. A standard tool, the *Hochschild-Serre spectral sequence*, turns this into the cohomology of $L$ in several rounds of cancellation. We must show that not too much cancels.
2. **Limit the cancellation.** The amounts that cancel are the ranks of certain linear maps, the *differentials*. The new ingredient is an inequality between these ranks. It holds because contraction with an element of the center is compatible with all the differentials.
3. **Turn it into a finite computation.** The unknown ranks and dimensions satisfy a list of linear inequalities. Finding the smallest possible $\dim H^\ast(L)$ under these inequalities is a *linear program*, a standard kind of optimization problem. There is one for each choice of a few small dimensions.
4. **Check the answers exactly.** For each linear program the files here contain a certificate, a list of whole numbers that proves the lower bound. It can be checked with exact arithmetic.

## Checking the computations

The certificates can be verified without a solver, using only the Python standard library:

```sh
cd ancillary
python3 -I check.py certs/*.json          # dim L/Z <= 9, and (dim L/Z, dim Z) = (11,6)
python3 -I check10.py certs10/*.json      # dim L/Z = 10
python3 -I check18.py certs18min/*.json   # dim L = 18
```

These scripts check the linear programming bounds only. The step from Lie algebras to linear programs is in the paper.

## Other files

- `ancillary/build.py`, `solve*.py`: code that generated the certificates (needs NumPy and SciPy).
- `lean/`: Lean 4 and Mathlib formalization of some lemmas for graded Lie algebras. It does **not** cover the main theorem.
