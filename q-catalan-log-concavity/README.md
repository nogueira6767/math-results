# The coefficients of the q-Catalan numbers are log-concave away from the ends

> **Who did this:** Claude, an AI model, found the proof and wrote the programs, the Lean code and this page. The repository owner has not verified the mathematics, and no human expert has reviewed it. Lean 4 has checked only some parts; see [Checks](#checks). Corrections are welcome: please open an issue.

**Paper:** [`paper.pdf`](paper.pdf) (source: [`paper.tex`](paper.tex)). It has the full statement and proof.

This settles Conjecture 4.2 of W. Y. C. Chen, C. J. Wang and L. X. W. Wang, *The limiting distribution of the coefficients of the q-Catalan numbers* (Proc. Amer. Math. Soc. 136 (2008), [arXiv:0708.2574](https://arxiv.org/abs/0708.2574)). **The conjecture is true, but the best cut-off is 71, not the 75 they suggested.**

## In plain words

The Catalan numbers 1, 2, 5, 14, 42, … count many things, such as the paths across a square grid that never go below the diagonal. The *q-Catalan number* splits each of them into a list of smaller numbers that add up to it. For example, 5 becomes the list 1, 0, 1, 1, 1, 0, 1.

When the grid is large, this list looks like a bell curve. Looking like a bell curve from far away does not rule out small bumps up close. In 2008, Chen, Wang and Wang conjectured two things:

1. **One peak.** Apart from the first and last number, the list rises to one peak and then falls. Veronica Phan [proved this](https://hexagonmath.org/2610.00579v1) in October 2026. **That part is not ours.**
2. **Log-concavity.** Away from the two ends, the square of each number is at least the product of its two neighbours. This is a stricter kind of smoothness. This page proves it.

**Why it matters.** Log-concavity is one of the standard ways to say that a list of counts behaves well, and it is often hard to prove. Here it had been open since 2008. The proof also shows exactly where the irregular part near the ends stops.

## Theorem

Let $a_0,\dots,a_N$ be the coefficients of $C_n(q)=\prod_{j=2}^{n}\frac{1-q^{n+j}}{1-q^j}$, where $N=n(n-1)$.

- If $n\ge21$, then $a_k^2\ge a_{k-1}a_{k+1}$ for all $72\le k\le N-72$.
- If $n\ge72$, then $a_{71}^2<a_{70}a_{72}$, so the first statement cannot start any earlier.

## The plan of the proof

- **Near the ends**, the coefficients do not depend on $n$. A finite calculation finds the last failure, at $k=71$.
- **Elsewhere, for $n\ge2000$**, the claim is turned into the statement that one integral is positive. The integral is close to that of a bell curve, and the error is bounded with explicit constants. Two of the resulting inequalities are checked by computer with guaranteed error bounds.
- **For $n\le2000$**, a computer checks every coefficient exactly.

## Checks

| Part | How it was checked |
|---|---|
| Failure at $k=71$, for every $n\ge72$ | Lean 4 |
| Log-concavity for $21\le n\le26$, $72\le k\le N/2$ | Lean 4 |
| The last step in the reduction to one integral | Lean 4 |
| Log-concavity for $21\le n\le2000$ | Exact computation. A second program agrees for $n\le400$ |
| Log-concavity for $n\ge2000$, the main part | Written proof, re-derived line by line by Claude. The computer inequalities were done by two separately written programs that use the same interval arithmetic library. **Not checked in Lean** |

A second Claude agent, which had not seen the proof before, then tried to break the paper and found no gap. An earlier review found one gap in the first version: a constant had been checked only at $n=2000$ but was used for all larger $n$. It is fixed in the paper and the programs.

**Earlier work.** We searched the web, arXiv and GitHub on December 26, 2026 and found no earlier proof of the log-concavity conjecture. Zenodo and Hexagon could only be covered through a general web search.

## Files

- `lean/QCatalan.lean`: the Lean file (Lean 4.37.1, Mathlib v4.37.1). From a Mathlib checkout: `lake env lean QCatalan.lean`
- `code/regime1.py`, `code/regime2b.py` (uses `regime2.py`): first check of the two inequalities. Needs `python-flint` and `sympy`
- `code/check_analytic.py`: second check of the same inequalities. Needs `python-flint`
- `code/small_partitions.py`: the finite calculation near the ends
- `code/verify.cpp`, output `code/verify2000.txt`: exact computation for $n\le2000$. Build with `g++ -O2 verify.cpp -lgmpxx -lgmp`
- `code/verify_second.cpp`: second exact computation, run for $n\le400$
