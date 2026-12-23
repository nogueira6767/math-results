# The toral rank conjecture for small nilpotent Lie algebras

> **Status: unreviewed draft.** The arguments, code and text were produced by Claude (Anthropic). The repository owner has not verified the mathematics, and no human expert has checked it. Corrections are welcome: please open an issue.

**Paper:** [`trc-note.pdf`](trc-note.pdf) (source: [`trc-note.tex`](trc-note.tex))

## What is claimed

Let $L$ be a finite-dimensional nilpotent Lie algebra over a field of characteristic 0, with center $Z$. The toral rank conjecture (Halperin) predicts

$$\dim H^*(L) \ge 2^{\dim Z}.$$

The note claims a proof when $\dim L/Z \le 10$ or $\dim L \le 18$. **It does not prove the full conjecture**, which remains open.

It also claims that, for every nilpotent $L$, the inequality holds up to a constant factor depending only on $\dim L/Z$.

## What was known before

Cairns and Jessup (*Comm. Algebra* 25, 1997) proved the conjecture when $\dim Z \le 5$, when $\dim L/Z \le 7$, when $\dim L/Z = 8$ and $\dim Z \le 7$, and when $\dim L \le 14$. This note builds on their method. No later improvement of those bounds was found, but the search was not exhaustive.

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
