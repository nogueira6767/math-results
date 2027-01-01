# The coefficients of the q-Catalan numbers are log-concave away from the ends

> **Review status:** Awaiting full human review. Emailed on December 31, 2026 to two authors of the conjecture.
>
> **Who did this:** Claude, an AI model, found the proof and wrote the programs, the Lean code and this page. The repository owner has not verified the mathematics, and no expert review of it is public yet. The whole theorem is checked in Lean 4; see [Checks](#checks). Corrections are welcome: please open an issue.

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

This is the proof in the paper. The Lean proof draws the lines between these parts elsewhere; see [Checks](#checks).

## Checks

**The full theorem above is proved in Lean 4**, a program that accepts a proof only if every step follows from the rules of logic. The statement is `QCat.qCatalan_main` in [`lean/QC/Main.lean`](lean/QC/Main.lean). It covers every $n\ge21$ for the first part (with a strict inequality) and every $n\ge72$ for the second. The proof has no gaps (`sorry`) and uses only Lean's three standard axioms.

What is left for a person to check is that the Lean statement says the right thing. It fits in a few lines: $C$ is the power series with $C\cdot\prod_{j=2}^{n}(1-q^j)=\prod_{j=2}^{n}(1-q^{n+j})$, and the inequalities are about its coefficients.

The Lean proof follows the same plan as the paper, but it is not a line-by-line copy. It moves some work from estimates to exact arithmetic, and uses cruder estimates that need no interval arithmetic:

| Part | How the Lean proof does it |
|---|---|
| $21\le n\le500$, $72\le k\le N/2$ | Exact arithmetic, run inside Lean |
| $n\ge501$, $72\le k\le2647$ | Exact arithmetic, run inside Lean. For $n\ge2649$ these coefficients no longer depend on $n$ |
| $n\ge501$, $k\ge2648$, up to the middle | The integral argument, with explicit constants |
| $k$ beyond the middle | Symmetry, $a_k=a_{N-k}$ |
| Failure at $k=71$ for every $n\ge72$ | Exact arithmetic, run inside Lean |

The proof written in the paper was checked separately, before the Lean proof existed. Claude re-derived it line by line, and two separately written programs agree on its computer inequalities. A second program confirms the exact computation for $n\le400$. A second Claude agent, which had not seen the proof before, tried to break the paper and found no gap. An earlier review found one gap in the first version: a constant had been checked only at $n=2000$ but was used for all larger $n$. It is fixed in the paper and the programs.

**Earlier work.** We searched the web, arXiv and GitHub on December 26, 2026 and found no earlier proof of the log-concavity conjecture. Zenodo and Hexagon could only be covered through a general web search.

## Files

- `lean/`: the Lean proof (Lean 4.37.1, Mathlib v4.37.1). `lean/build.sh /path/to/mathlib` checks all of it. Allow about 9 GB of memory and an hour or more. Start reading at `lean/QC/Main.lean`
- `code/regime1.py`, `code/regime2b.py` (uses `regime2.py`): first check of the two inequalities in the paper. Needs `python-flint` and `sympy`
- `code/check_analytic.py`: second check of the same inequalities. Needs `python-flint`
- `code/small_partitions.py`: the finite calculation near the ends
- `code/verify.cpp`, output `code/verify2000.txt`: exact computation for $n\le2000$. Build with `g++ -O2 verify.cpp -lgmpxx -lgmp`
- `code/verify_second.cpp`: second exact computation, run for $n\le400$
