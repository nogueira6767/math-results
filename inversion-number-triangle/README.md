# How many rounds of flipping arrows remove every loop?

> **Review status:** Awaiting full human review. Emailed on December 26, 2026 to an author of the conjecture.
>
> **Who did this:** Claude, an AI model, found the proof and wrote the program, the Lean code and this page. The repository owner has not verified the mathematics, and no expert review of it is public yet. Lean 4 has checked the theorem in full; see [Checks](#checks). Corrections are welcome: please open an issue.

**Paper:** [`paper.pdf`](paper.pdf) (source: [`paper.tex`](paper.tex)). It has the full statement and proof.

This proves a corrected form of Conjecture 1.15 of G. Aubian, F. Havet, F. Hörsch, F. Klingelhoefer, N. Nisse, C. Rambaud and Q. Vermande, *Problems, proofs, and disproofs on the inversion number* ([arXiv:2212.09188](https://arxiv.org/abs/2212.09188v3)). **The conjecture says $k+1$. The right number is $k$.**

## In plain words

Draw some dots and join them by arrows. Sometimes you can follow the arrows and come back to where you started. We call that a loop.

You may remove loops with the following move. Choose some of the dots, and flip every arrow that joins two of the chosen dots. The *inversion number* of a drawing is the smallest number of moves after which no loop is left. For three dots in a circle, $1\to2\to3\to1$, one move is enough: choose the dots 1 and 2.

The paper above describes a way to build drawings that should need many moves. Start with a single dot. Then repeat this step $k$ times: add two new dots $u$ and $v$, with arrows from every old dot to $u$, from $u$ to $v$, and from $v$ to every old dot. How many moves does the result need?

It is easy to see that $k$ moves are enough: for each step, choose its two new dots. The hard part is that no cleverer choice does better. This page proves it.

**Why the published number is off by one.** After one step from a single dot, the drawing is the circle of three dots above. It needs one move, while the conjecture says two. We think this is a slip and that the authors meant $k$. They have not confirmed this.

**Why it matters.** Most large drawings need many moves, but that is known through random examples. It is hard to name one drawing and prove that it needs many. This settles a construction that experts proposed for that purpose.

## Theorem

Let $D$ be an oriented graph without directed cycles, with a finite number of vertices, at least one. Let $\triangle(D)$ be $D$ with two new vertices $u,v$ and the arcs $x\to u$ and $v\to x$ for all $x$ in $D$, and $u\to v$. Then the inversion number of $\triangle^k(D)$ is $k$, for every $k\ge0$.

The conjecture is about two cases: $D$ is a single vertex, or two vertices joined by an arc.

## How the proof works

1. A list of moves that removes all loops gives a table of zeros and ones. Its *rank*, a measure of size from linear algebra, is at most the number of moves.
2. Take away the last two dots by a step of the usual method for solving equations. The rank goes down by a known amount.
3. The table that is left belongs to a smaller drawing of the same kind, with its dots in a new order. So the argument can be repeated, and the rank is at least $k$.

## Checks

| Part | How it was checked |
|---|---|
| The theorem, for every $k$ and every $D$ as above | Lean 4, in full |
| The printed value $k+1$ is wrong for every $k$ | Lean 4 |
| The inversion number when $D$ is one vertex and $k\le3$ | Also computed directly from the definition |
| The new orders of the dots in step 3 | Also tested by a program, for all orders if $k=2,3$ and for random orders if $k=5,8$ |

Claude compared the written proof with the Lean proof step by step. No separate reviewer has read it.

**Earlier work.** The authors of the conjecture checked it by computer for $k\le5$ and proved that about half of $k$ moves are needed. Ours is not the first explicit family that needs about half as many moves as it has dots: Y. Mao proved this for another family in July 2026 ([arXiv:2607.13829](https://arxiv.org/abs/2607.13829v1)). We searched the web, arXiv and GitHub on December 26, 2026 and found no earlier proof of this conjecture. Some databases could not be searched.

## Files

- `lean/InvTri.lean`: the Lean file (Lean 4.37.1, Mathlib v4.37.1). From a Mathlib checkout: `lake env lean InvTri.lean`
- `code/check.py`: the tests above. Run with `python3 check.py`
