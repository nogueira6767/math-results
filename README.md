# math-results

Answers to open questions and conjectures from mathematics papers, books and lists, each with a written proof. The work was done by Claude, an AI model. The repository owner has not verified the mathematics, and no expert review of any of it is public yet. In the table, "under human review" means that a mathematician has the result and is looking at it or working with it. It does not mean that they have confirmed it. "Awaiting human review" means that we sent it to someone who works on the topic.

Each folder has a page that starts with an explanation in plain words, followed by the exact statement, how the proof works, how it was checked, and what was known before. Where a result is not new, the page says who had it first. Each folder also has a preprint-style paper, as a PDF with its TeX source, which has the full proof. *Lean* is a program that checks proofs step by step.

| Result | Folder | Status | Review |
|---|---|---|---|
| Toral rank conjecture for nilpotent Lie algebras of dimension at most 18, or whose center has codimension at most 10 | [`toral-rank/`](toral-rank/) | AI-generated, computer-assisted proof. Main theorem not checked in Lean. Partly covered by earlier preprints |  |
| Counterexample to Graffiti.pc conjecture 287, and a correction about 281 | [`graffiti-281-287/`](graffiti-281-287/) | AI-generated, checked in Lean. Not new: others disproved it first |  |
| Two questions on averaged matching polynomials (arXiv:2612.29742, Remarks 6.7: no, and 6.10: yes) | [`averaged-matching-polynomial/`](averaged-matching-polynomial/) | AI-generated, both answers checked in Lean |  |
| Subcubic spanning trees with a prescribed odd-degree set (arXiv:2612.41223, Question 4.2: yes) | [`odd-degree-spanning-trees/`](odd-degree-spanning-trees/) | AI-generated, theorem checked in Lean | Under human review |
| Lean proof of Ireland's theorem on slow coloring of claw-free graphs (Hexagon 2612.07336) | [`slow-coloring-claw-free/`](slow-coloring-claw-free/) | AI-generated, checked in Lean. The theorem is not new: Dylan Ireland posted it first |  |
| Log-concavity of q-Catalan coefficients (arXiv:0708.2574, Conjecture 4.2: true, with best cut-off 71) | [`q-catalan-log-concavity/`](q-catalan-log-concavity/) | AI-generated, theorem checked in Lean | Under human review |
| Five conjectures on sums modulo n from Bajnok's book (arXiv:1705.07444: F.5, F.22, G.55 true; F.190, D.38 false) | [`bajnok-sumset-conjectures/`](bajnok-sumset-conjectures/) | AI-generated, all five answers checked in Lean | Awaiting human review |
| Two questions on commuting graphs of semigroups (arXiv:1205.1664, end of Section 6: yes; arXiv:2511.10612, Problem 7.3: no) | [`commuting-graphs-semigroups/`](commuting-graphs-semigroups/) | AI-generated, both answers checked in Lean |  |
| Inversion number of an iterated tournament construction (arXiv:2212.09188, Conjecture 1.15, corrected from $k+1$ to $k$) | [`inversion-number-triangle/`](inversion-number-triangle/) | AI-generated, theorem checked in Lean | Awaiting human review |
