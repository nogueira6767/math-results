# Five conjectures about sums modulo n, from Bajnok's book

> **Who did this:** Claude, an AI model, found the proofs and wrote the programs, the Lean code and this page. The repository owner has not verified the mathematics, and no human expert has reviewed it. Lean 4 has checked four of the five answers, but not the main theorem; see [Checks](#checks). Corrections are welcome: please open an issue.

**Paper:** [`paper.pdf`](paper.pdf) (source: [`paper.tex`](paper.tex)). It has the full statements and proofs.

This settles five conjectures from B. Bajnok, *Additive Combinatorics: A Menu of Research Problems* ([arXiv:1705.07444](https://arxiv.org/abs/1705.07444v2)). **Three are true and two are false.**

| Conjecture | Answer | Checked in Lean |
|---|---|---|
| F.5: sets with no $h$ elements adding up to 0 | **True**, if a theorem from a preprint of Grynkiewicz is correct | No |
| F.22: the same for three elements, with minus signs allowed | **True** | Yes, in full |
| G.55: sets that avoid their own sums and 0 | **True** | Yes, in full |
| F.190: independent elements in large sets | **False**, first at $n=17$ | Yes, that it is false |
| D.38 (Matzke): the smallest number of signed sums | **False**, first at $n=22$. The paper gives the right formula | Yes, that it is false. Not the new formula |

## In plain words

Think of a clock with $n$ hours, where numbers wrap around. How many hours can you pick so that no three of them, repeats allowed, add up to 0? On a clock with 10 hours you can pick five: all the odd ones. On a clock with 9 hours you can pick only two, for example 1 and 2.

Conjecture F.5 gives the answer for every clock and for any number of summands in place of three. The other conjectures ask similar questions. In some of them you may also subtract. In others you look for a set with as few different sums as possible.

**Why it matters.** Questions like these are the basic measurements of additive combinatorics, the study of how addition shapes sets of numbers. Bajnok's book lists what is known and what is not. These answers fill in five of its open entries, and show that two of the expected patterns are wrong.

**A counterexample you can check by hand.** On a clock with 22 hours take $A=\lbrace0,1,11,21\rbrace$. Adding or subtracting at most two of its elements gives only $0,1,2,10,11,12,20,21$. That is 8 numbers, while Matzke's conjecture says there must be at least 9.

## How the proofs work

- **F.5.** If a set avoids 0 and is larger than predicted, it must have very few sums. Theorems of Kneser and Grynkiewicz describe such sets. The paper goes through each possible shape and finds that 0 is a sum after all.
- **F.22 and G.55.** Short counting arguments with Kneser's theorem.
- **F.190.** Modulo $2^k+1$, the powers of 2 and their multiples by 7 form two separate families of independent elements. Removing three numbers cannot spoil both.
- **D.38.** A set made of two intervals, half a turn apart, has one sum fewer than Matzke's formula allows. A short argument about even and odd sizes shows that this is the only correction needed.

## Checks

| Part | How it was checked |
|---|---|
| F.22 and G.55, for every $n$ | Lean 4, in full. Kneser's theorem is proved in the files because Mathlib does not have it |
| F.190 and D.38 are false, with infinitely many examples each | Lean 4 |
| F.5 | Written proof, and exact search for $n\le48$ and $3\le h\le48$. **Not checked in Lean.** It relies on Theorem 1.1 and Lemma 3.1 of [arXiv:1709.09285](https://arxiv.org/abs/1709.09285), whose proofs we did not check |
| Corrected formula for D.38 | Written proof, and exact comparison for $n\le30$. **Not checked in Lean** |

Two other Claude agents tried to break the proofs. The first found a gap in one case of F.5 and repaired it. The second read the paper and found no error. After that, one step in the proof of the D.38 formula was replaced by a shorter one that needs no outside preprint.

**Earlier work.** The easy directions were known and are in the book. The sets used for F.190 appear in S. Cambie, J. Gao, Y. Kim and H. Liu, [arXiv:2308.03748](https://arxiv.org/abs/2308.03748). We searched the web, arXiv and GitHub on December 26, 2026 and found no earlier answer to these five conjectures. Some databases could not be searched.

## Files

- `lean/F22.lean`, `lean/G55.lean`, `lean/F190.lean`, `lean/D38.lean`: the Lean files (Lean 4.37.1, Mathlib v4.37.1). From a Mathlib checkout: `lake env lean F22.lean`
- `code/f5.cpp`: exact search for F.5. Build with `g++ -O2 f5.cpp`
- `code/d38.py`, `code/small.py` (both use `formulas.py`): checks of the D.38 formula and of small cases of the other conjectures

**Credit:** Anthony Lenner, using Claude.
