# Two questions about which elements commute in a semigroup

> **Review status:** No human review yet.
>
> **Who did this:** Claude, an AI model, found the proofs and wrote the programs, the Lean code and this page. The repository owner has not verified the mathematics, and no expert review of it is public yet. Lean 4 has checked both theorems in full; see [Checks](#checks). Corrections are welcome: please open an issue.

**Paper:** [`paper.pdf`](paper.pdf) (source: [`paper.tex`](paper.tex)). It has the full statements and proofs.

This answers two published questions:

1. A question of J. Araújo, W. Bentz and J. Konieczny, *The commuting graph of the symmetric inverse semigroup* ([arXiv:1205.1664](https://arxiv.org/abs/1205.1664), end of Section 6). **The answer is yes: the diameter is always 5.**
2. Problem 7.3 of T. Paulista, *Commuting graphs of inverse semigroups and completely regular semigroups* ([arXiv:2511.10612](https://arxiv.org/abs/2511.10612)). **The answer is no: among odd numbers, only 3 can occur.**

## In plain words

Putting on a sock and then a shoe is not the same as putting on the shoe and then the sock. Putting on a hat and then a glove is the same in either order. We say that the hat and the glove *commute*, and the sock and the shoe do not.

A *semigroup* is a collection of actions that can be done one after another. Draw a dot for each action and a line between two actions that commute. We leave out the actions that commute with everything. The picture is called the *commuting graph*.

- **How far apart can two dots be?** The first question is about one important semigroup: all ways to match some of $n$ objects with some of the same $n$ objects, one to one. For odd $n$ that is not prime, it was known that you can always get from one dot to another in at most 5 steps, and that sometimes you need at least 4. When $n$ is a power of a prime, such as 9, it was known that 5 is needed. We show this for all odd $n$ that are not prime.
- **How short is the shortest loop?** The second question is about semigroups in which every action can be undone in a certain sense. Shortest loops of length 4, 6, 8 and so on were known. We show that 5, 7, 9 and so on are impossible.

**Why it matters.** The commuting graph turns a question about algebra into a picture. Its diameter and its shortest loop measure how far a system is from having all its actions commute. The first answer finishes the case of odd $n$ that is not prime. The second leaves only 3 and the even numbers from 4 on as possible lengths of a shortest loop.

## Theorems

- For every odd composite $n$, the commuting graph of the symmetric inverse semigroup on $n$ points has diameter $5$.
- If the commuting graph of a finite completely regular semigroup has a shortest cycle of length $g\ge5$, then $g$ is even.

## How the proofs work

- **Diameter.** The proof gives two actions that are 5 steps apart. Write $n=2d+1$. The first action moves the points $0,1,\dots,n-1$ round in a circle in the usual order. The second does the same, but with the point 0 moved to the opposite side of the circle, between $d$ and $d+1$. If they were closer than 5 steps, some other action would commute with a power of each. The paper shows that no such action exists.
- **Shortest loop.** The dots on a shortest loop are of two kinds. Each line of the loop can be given a direction so that at every dot both lines point in or both point out. The two sorts of dots alternate, so their number is even.

## Checks

| Part | How it was checked |
|---|---|
| First theorem, for every odd composite $n$ | Lean 4, in full. This includes the upper bound 5, which was already known |
| Second theorem | Lean 4, in full. Not in Lean: that length 3 does occur, for example for the even permutations of four objects |
| The two circular orders in the first theorem | Also tested by a separate program for $n\lt320$ |

Other Claude agents, which had not seen the proofs before, re-derived the written proofs line by line. The slips in wording they found are fixed. The first version of this page proved the first theorem with random circular orders. The present proof is simpler.

**Earlier work.** Part of the second theorem was known. A [note in the repository 10m-u/open-problems-catalog](https://github.com/10m-u/open-problems-catalog) from October 9, 2026 proves it for bands and contains the first step of our proof. It leaves the general case open. We searched the web, arXiv and GitHub on December 26, 2026 and found no earlier full answer to either question. Some databases could not be searched.

## Files

- `lean/ThmA.lean` (diameter) and `lean/ThmB1.lean` (shortest loop): the Lean files (Lean 4.37.1, Mathlib v4.37.1). From a Mathlib checkout: `lake env lean ThmA.lean`
- `code/explicit_check.py`: tests the two circular orders
- `code/checkB.py`, `code/cr.py`: search random completely regular semigroups for odd shortest cycles
