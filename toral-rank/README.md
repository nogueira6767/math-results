# The toral rank conjecture for small nilpotent Lie algebras

> **Status: unreviewed draft.** The arguments, code and text were produced by Claude (Anthropic). The repository owner has not verified the mathematics, and no human expert has checked it. Corrections are welcome: please open an issue.

**Paper:** [`trc-note.pdf`](trc-note.pdf) (source: [`trc-note.tex`](trc-note.tex))

## What is claimed

Let $L$ be a finite-dimensional nilpotent Lie algebra over a field of characteristic 0, with center $Z$. The toral rank conjecture (Halperin) predicts

$$\dim H^*(L) \ge 2^{\dim Z}.$$

The note claims a proof when $\dim L/Z \le 10$ or $\dim L \le 18$. **It does not prove the full conjecture**, which remains open. For nilpotency class at most 3, these cases were already covered by an earlier preprint of Peng and Wu (see below), so what may be new is class 4 and higher.

It also claims that, for every nilpotent $L$, the inequality holds up to a constant factor depending only on $\dim L/Z$.

## What was known before

Cairns and Jessup (*Comm. Algebra* 25, 1997) proved the conjecture when $\dim Z \le 5$, when $\dim L/Z \le 7$, when $\dim L/Z = 8$ and $\dim Z \le 7$, and when $\dim L \le 14$. This note builds on their method.

Two preprints by Qian Peng and Peiwei Wu, both dated December 13, 2026, overlap with this note:

- [*Halperin's Toral Rank Conjecture in Rank Four*](https://doi.org/10.5281/zenodo.25142216), Theorem 1.4, proves the inequality for nilpotency class at most 3 when $\dim Q/[Q,Q] \le 16$ (with $Q = L/Z$) or $\dim Z \le 120$. This contains the class 3 part of the claim above.
- [*The Toral Rank Conjecture for c-Symplectic Spaces through Dimension 16 and Rank 6*](https://doi.org/10.5281/zenodo.25132266) covers symplectic nilpotent Lie algebras over $\mathbb{Q}$ when $\dim L \le 16$ or $\dim Z \le 6$.

No earlier proof was found for the remaining cases in class 4 and higher, but the search was not exhaustive.

**Correction, December 23, 2026.** The first version of this page said that no later improvement of the Cairns and Jessup bounds had been found. That was wrong: it missed the two preprints above.

## The idea

Contraction by central elements acts on the Hochschild-Serre spectral sequence of $Z \subset L$. This limits how fast the ranks of the differentials can grow. Adding that to standard constraints gives a family of linear programs, and lower bounds for them are certified in exact arithmetic.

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
