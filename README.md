# When two knots are easier to undo together

**Ender Bailey using Claude Opus 5.6**

The unknotting number u(K) is the fewest crossing changes that undo a knot K. For a long time it was expected that
u(K # J) = u(K) + u(J) for a connected sum. [Brittenham and Hermiller](https://arxiv.org/abs/2506.24088) showed in 2025 that this is false. We call K and J
*partners* if u(K # J) < u(K) + u(J).

This repository gives infinite families of partners for the knots 3_1, 4_1, 5_1, 6_2, 7_6, 7_7 and 8_13, with files that let you check them.

> **Status.** No one outside this project has checked these results. They were found, proved, programmed and written up by an AI
> (Claude), guided by Ender Bailey with prompts. Please read the "How sure" column, and tell us about mistakes by opening an issue.

## Results

In each row, the same three crossing changes undo the sum of the fixed knot and the partner, for **every** whole number n. The partner is a two-bridge knot, given by its
fraction, with mirror images chosen as in the certificate. The sum fails to add for the n in the third column.

| Fixed knot | Partner | Fails for | Smallest cases | How sure | New? |
|---|---|---|---|---|---|
| 5_1 | P_n = (48n - 17)/48 | every n | 8_2, 9_8, 11a_140 | **A** for n <= 0, **B** for n >= 1 | yes, except 8_2 |
| 5_1 | Q_n = (112n - 41)/112 | every n | 9_20, 10_41, 12a_528 | **A** for n <= 0, **B** for n >= 1 | yes |
| 4_1 | L_n = (46n + 21)/(11n + 5) | n = 2 and even n >= 6 | 13a_1475 | **B** for n >= 6, **C** for n = 2 | yes |
| 4_1 | T_n = N(1/2 - (55n + 24)/(16n + 7)) | n = 2 and even n >= 6 | 13a_1295 | **C** | yes |
| 4_1 | G_n = (124n - 47)/(29n - 11) | even n >= 4 | 15a_71350 | **D** | yes |
| 3_1 | S_n = (224n + 97)/(127n + 55) | n = 0, n = 2 and n >= 4 | 12a_763 | **D** (3 changes for n = 0: **A**) | yes |
| 6_2 | V_n = (60n + 13)/(23n + 5) | odd n >= 3 | 13a_2697 | **D** | yes |
| 6_2 | U_n = (60n - 23)/(13n - 5) | even n >= 4 | 13a_4293 | **D** | yes |
| 6_2 | Y_n = (30n + 13)/(7n + 3) | n = 2 and even n >= 6 | 11a_144 | **D** | yes |
| 7_6 | V_n | odd n >= 3 | 13a_2697 | **D** | yes |
| 7_7 and 8_13 | W_n = (100n + 37)/(27n + 10) | even n >= 0 | 9_13, 13a_2125 | **D** (3 changes for n = 0: **A**) | yes |
| 7_7 and 8_13 | Z_n = (100n - 27)/(37n - 10) | even n >= 4 | 14a_10140 | **D** | yes |
| 4_1 | K_n = (76n + 33)/(23n + 10) | even n >= 0 | 9_10 | **B** for n >= 6, else **C** | no: [2603.07955](https://arxiv.org/abs/2603.07955) |
| 3_1 | R_n = (104n + 37)/104 | n = 2, n = 4 and n >= 6 | 14a_7385 | **B** for n >= 7, else **C** | no: [2611.29233](https://arxiv.org/abs/2611.29233) |

How sure:

- **A**: proved in Lean, with no assumptions about knots beyond the diagram rules in [lean/README.md](lean/README.md#what-you-still-have-to-trust).
- **B**: proved in Lean from one assumption, written out there. For P_n and Q_n it is a theorem of Kanenobu and Murakami (1986). For L_n, K_n and R_n
  it is one statement that we put together from results of Owens, Gordon and Litherland, and Donaldson. **Its wording needs an expert reader.**
- **C**: Lean proves that three changes are enough. That the partner needs three is proved on paper, with a finite computer check.
- **D**: three changes are checked by computer (SnapPy and Regina). That the partner needs three is proved on paper, with a finite computer check.

More, with proofs, in [docs/families.md](docs/families.md):

- **Any tangle can take the place of the row of n crossings.** If the tangle comes undone when its ends are joined, three changes still undo the sum. That gives partners
  that are not two-bridge knots. For 5_1 it is **A**, and so is a rule for when these sums fail.
- **Some exact values.** u(5_1 # P_n) = 3 for n = 4 mod 5 and u(5_1 # Q_n) = 3 for n = 3 mod 5 (paper). u(4_1 # L_n) = u(4_1 # T_n) = 3 for even n >= 6 (paper and computer).
- **Every torus knot except the trefoil** can take the place of 5_1, by an argument of Brittenham and Hermiller.

[docs/step-law.md](docs/step-law.md) has a condition that every step in such a family must meet: the determinants a n + b and a' n + b' before and after a crossing change satisfy
|a b' - a' b| = 2 t² for a whole number t. That is **A**.

## What is new, and what is not

"New" means that we did not find it in the literature. We searched arXiv and the web on 2026-12-26, and searched the full text of
[2601.18757](https://arxiv.org/abs/2601.18757), [2603.07955](https://arxiv.org/abs/2603.07955), [2608.25256](https://arxiv.org/abs/2608.25256),
[2609.09861](https://arxiv.org/abs/2609.09861), [2610.25430](https://arxiv.org/abs/2610.25430) and [2611.29233](https://arxiv.org/abs/2611.29233)
for the knots and determinants in the table. If you know an earlier source, please tell us.

**Not new:**

- That unknotting numbers can fail to add, and the first partners of 7_1, 4_1 (9_10) and 5_1 (8_2): Brittenham and Hermiller,
  [2506.24088](https://arxiv.org/abs/2506.24088) and [2601.18757](https://arxiv.org/abs/2601.18757).
- The families K_n for 4_1 and R_n for 3_1: Dranowski, Kabkov and Tubbenhauer, [2603.07955](https://arxiv.org/abs/2603.07955) (Theorem 5B.2) and
  [2611.29233](https://arxiv.org/abs/2611.29233) (Theorem 1A.1). R_0 = 10_6 with three changes is due to Brittenham and Hermiller.
- **5_1 already had infinitely many partners.** Corollary 4B.1 of 2611.29233 makes the R_n partners of every nontrivial positive braid knot. With 5_1 that gives at most 4
  changes, not 5. What we add for 5_1 is two families with u = 2 whose sums need at most 3.
- **The method.** Varying one row of crossings, putting a circle around it and matching the links with SnapPy is Section 2C of 2611.29233. The lower bounds
  by lattice embeddings follow Section 5E of 2603.07955 and Section 3A of 2611.29233, which rest on Owens.
- **The idea that any tangle can sit in the free spot.** In Section 5D of 2603.07955 the spot is a sealed disc that no move enters. Partners of 4_1 that are not
  two-bridge knots are in Remark 5E.3 there.
- u(12a_763) = 3 and u = 3 for 11a_144, 13a_1295, 13a_1475, 13a_2125, 13a_2697 and 13a_4293: Gebel and Prangley, [2608.25256](https://arxiv.org/abs/2608.25256). u(9_13) = 3: Owens.

We found no published partner for 6_2, 7_6, 7_7 or 8_13.

## Check it yourself

**The table, without Lean.** About a minute and a half:

    pip install -r requirements.txt
    python check_all.py

This runs both computer checks on every certificate in [results/certificates](results/certificates), compares the knots with the fractions above, and re-does the lower bounds.
`python -m unittest` runs the tests, which also make sure that wrong certificates are refused. It needs a C++ compiler (g++) and a few minutes. `test_ball` uses random triangulations, so its time varies.
We ran it with Python 3.13 on Linux.

**The Lean proofs.** They need Lean 4.33.0 and nothing else, not even Mathlib:

    cd lean
    lake build

The build prints the axioms that each theorem uses. [lean/README.md](lean/README.md) lists the theorems, what you still have to trust, and what to do if memory runs out.

| Folder | What is in it |
|---|---|
| `results/certificates` | Diagrams (PD codes) and the crossings to change. `family_*.json` are the families |
| `docs` | Proofs |
| `lean` | Lean proofs, and the tools that wrote the long ones |
| `knotknower` | Python and C++ code: the checks (`family.py`, `ball.py`, `plumbing.py`, `twobridge.py`, `trefoil.py`) and the search that found most families (`spot.py`, `clasp.py`, `walk.cpp`) |

The search code is here as we used it. A search that finds nothing proves nothing, so we make no claims from empty searches. Some of its other uses need tables that are not included.

## Who did what

- **Ender Bailey** chose the problem and the goals and guided the work with prompts, and is responsible for this repository.
- **Claude Opus 5.6** (Anthropic) did the literature search, the computer searches, the proofs on paper and in Lean, the code and the text.

## Credits

The results stand on other people's work.

- **Ideas and first examples:** Mark Brittenham and Susan Hermiller; Anne Dranowski, Yura Kabkov and Daniel Tubbenhauer.
- **Theorems we use:** Brendan Owens, [Unknotting information from Heegaard Floer homology](https://arxiv.org/abs/math/0506485); Simon Donaldson on definite 4-manifolds; Cameron Gordon and
  Richard Litherland on the signature of a link; Taizo Kanenobu and Hitoshi Murakami, Two-bridge knots with unknotting number one (Proc. AMS 98, 1986); Martin Scharlemann,
  Unknotting number one knots are prime (1985); W. B. R. Lickorish and [Alexander Stoimenow](https://arxiv.org/abs/math/0405076) on the linking form; Peter Ozsváth and Zoltán Szabó on
  correction terms; José Montesinos on double branched covers. Others are named where they are used.
- **Data:** [KnotInfo](https://knotinfo.org) by Charles Livingston and Allison Moore, through Sebastian Oehms' [database_knotinfo](https://github.com/soehms/database_knotinfo). Diagrams of
  named knots are KnotInfo's. `greene_table.json` is copied from Section 7.2 of [Joshua Greene's paper](https://arxiv.org/abs/0805.1381). The DT codes and the braid in `published.py` are from Brittenham and Hermiller.
- **Software:** [SnapPy](https://snappy.computop.org) and Spherogram by Marc Culler, Nathan Dunfield, Matthias Goerner, Jeffrey Weeks and others; [Regina](https://regina-normal.github.io) by Benjamin Burton,
  Ryan Budney, William Pettersson and others; the knot Floer homology program by Zoltán Szabó; [Lean 4](https://lean-lang.org); NumPy; PARI.

None of these people have seen or endorsed this work, as far as we know.

## Cite and reuse

[CITATION.cff](CITATION.cff) has the citation. Everything here is under the [MIT License](LICENSE). SnapPy, Regina and database_knotinfo are not included here and have their own licences (GPL).
