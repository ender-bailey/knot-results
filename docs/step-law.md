# The step law

A necessary condition that every crossing change in a family has to meet. Labels: **proved in Lean**, **proved** on paper, **computed**.
Nobody outside this project has checked it. The parts are classical, and we make no claim that the law is new.

## The step law

All known families have the same form. Fifteen of them are checked here. A sum of a fixed knot and a partner has a free spot. For every row of n crossings in the spot, the same three
crossing changes outside it lead to the unknot. So there are four stages: the sum, two middle knots, and the unknot. The determinant of
a stage is |a n + b| for every n.

**Law.** If one crossing change outside the spot takes (a, b) to (a', b'), then **|a b' - a' b| = 2 t² for a whole number t.**

| Family | Sum | After change 1 | After change 2 | t for the three changes |
|---|---|---|---|---|
| 3_1 with R_n (published) | (312, 111) | (64, 23) | (288, 103) | 6, 4, 12 |
| 4_1 with K_n (published) | (380, 165) | (154, 67) | (72, 31) | 5, 5, 6 |
| 4_1 with L_n | (230, 105) | (64, 29) | (32, 15) | 5, 4, 4 |
| 4_1 with T_n | (470, 205) | (226, 99) | (722, 315) | 10, 12, 19 |
| 5_1 with P_n | (240, 85) | (136, 49) | (72, 25) | 10, 8, 6 |
| 5_1 with Q_n | (560, 355) | (264, 167) | (200, 127) | 10, 8, 10 |
| 6_2 with V_n | (660, 143) | (326, 71) | (338, 73) | 11, 10, 13 |
| 6_2 with U_n | (660, 253) | (346, 133) | (1352, 519) | 11, 11, 26 |
| 6_2 with Y_n | (330, 143) | (184, 79) | (128, 55) | 11, 2, 8 |
| 7_6 with V_n | (1140, 247) | (454, 99) | (450, 97) | 19, 16, 15 |
| 7_7 with W_n | (2100, 777) | (1034, 383) | (1250, 463) | 21, 2, 25 |
| 8_13 with W_n | (2900, 1073) | (1466, 543) | (1682, 623) | 29, 2, 29 |
| 8_13 with Z_n | (2900, 783) | (1446, 391) | (1458, 393) | 29, 30, 27 |
| 7_7 with Z_n | (2100, 567) | (1254, 339) | (1250, 337) | 21, 24, 25 |
| 3_1 with S_n | (672, 291) | (136, 59) | (72, 31) | 6, 4, 6 |

The pairs are up to sign, and n is the row in the certificate, which can be shifted or reversed against the n in families.md. The last stage is
always (0, 1). The last nine were found after the law was written down, and fit it. With U, Y, V for 7_6, W and Z, the first change is on the varying knot.

| Statement | Status | Where |
|---|---|---|
| The law, for every diagram, every crossing outside the spot and rows of any length | **proved in Lean**, no assumptions | `spot_law` in `StepLaw.lean` |
| The numbers in the table, for the 45 diagrams of the certificates and every row | **proved in Lean**, no assumptions | `StepTable.lean`, written by `lean/tools/steps.py` |
| **Every diagram of the unknot has determinant 1 or -1** | **proved in Lean**, no assumptions | `unknot_det` in `Unit.lean` |
| The last change of a route needs a = 2 t², from the diagrams alone | **proved in Lean**, no assumptions | `last_change` in `Unit.lean` |
| For other knots, the determinant stays the same when a diagram is redrawn | classical (Goeritz), **not in Lean** | needed to go from the first stage to the second and third |

In Lean, "determinant" means that of the reduced Goeritz matrix of the diagram. The law compares one diagram before and after a change, so it needs nothing else.

**How Lean gets the determinant of the unknot.** The matrix changes its size when a diagram is redrawn, so we follow something else through the Reidemeister moves (`Fill.lean`): if the
matrix kills a function x on the white regions, in any commutative ring, then there is a function B on the black regions such that x + B, put on the edges, does not change where
an edge passes over another. That is a Fox colouring. For the unknot all colourings are constant (`Tints.lean`), so x is constant too (`killed_even`). A prime that divides the determinant would give an x that is not
constant modulo that prime (`kernel`). So no prime divides it.

**Proof.** Colour the diagram so that the regions below and above the spot are white, and let G be the Goeritz matrix without the row. A row of n crossings adds
n vv^T, where v is the difference of those two regions. Changing a crossing adds ±2 uu^T, where u is the difference of its two regions. A determinant is linear
in each such square, which gives a n + b. If G is invertible, Cramer's rule gives a b' - a' b = ±2 (u^T adj(G) v)², and the entries of adj(G) are whole
numbers. If it is not, use a longer row.

**Related work:** the parts are classical. For a single pair of knots there are related results on the linking form (Lickorish 1985), and the identity behind the square is Jacobi's.

## The same law for the Alexander polynomial

The determinant is the Alexander polynomial at t = -1, and the law holds for the whole polynomial. Rows of one parity are taken together, so that one step in k adds
two crossings to the row.

**Law.** Let the two strands of the row run in opposite directions. Then the Alexander polynomial of a stage, symmetric and with value 1 at t = 1, is A k + B. If one crossing change outside the spot takes
(A, B) to (A', B'), then **A B' - A' B = ±(t - 2 + 1/t) g(t) g(1/t) for a polynomial g with whole coefficients**, up to a power of t. The sign is that of the changed crossing times one sign for the
whole family.

| Statement | Status | Where |
|---|---|---|
| The law for every Seifert matrix V, when the row adds k v v^T to V and the change adds e u u^T | **proved in Lean**, no assumptions | `norm_law` in `NormLaw.lean` |
| The sign rule at t = -1: the square has the sign e of the crossing | **proved in Lean**, from the law | `sign_rule` |
| Before the last change, A itself is ±(t - 2 + 1/t) g(t) g(1/t) | **proved in Lean** | `norm_law_last` |
| A row and a crossing change act on a Seifert matrix in this way, for one common V | classical, **not in Lean** | below |
| The Alexander polynomial from a Seifert matrix does not depend on the choice | classical, **not in Lean** | |
| The law and the sign rule for all changes of the fifteen families, even and odd rows | **computed**, 90 of 90 | `normlaw.certificate`, four families in `tests/test_normlaw.py` |

In Lean the polynomials have two variables x and y, with t = x/y. The matrix is x V - y V^T, and exchanging t and 1/t is exchanging x and y.

**The classical step.** Adding k full twists to two strands that run in opposite directions is surgery on a circle around them. The same holds for a crossing change. The two circles bound disjoint
discs and have linking number 0 with the knot, so the knot has a Seifert surface that misses both. For curves a, b on the surface, the twists change the linking number of a and b by a multiple of
lk(a, c) lk(b, c), where c is the circle. That is a square v v^T for the row and a square u u^T for the change.

**Proof of the law.** For any square matrix M, put M + c u u^T in place of M. Then (v^T adj M v) det(M + c u u^T) - (v^T adj(M + c u u^T) v) det M = c (u^T adj M v)(v^T adj M u). This is Jacobi's identity for two rows
(`jacobi`, `pair_law`). For M = x V - y V^T the transpose is the same matrix with x and y exchanged, up to sign. So the two factors on the right are g(x, y) and -g(y, x).

Each part is classical, and for one crossing change there is related work on the Blanchfield form.

**What g is (computed).** At the first change of R, K, L, T, P, Q and V, g is the Alexander polynomial of the fixed knot, times t - 1 if r = 1/2.

## What follows from it

1. **The last change needs a = 2 t²** (`last_change`, proved in Lean from the diagrams, with no classical step left out). If one change outside the row gives the unknot for three sizes of the row in a row, a is twice a square. In the table a is 288, 72, 32, 722, 72, 200, 338, 1352, 128, 450, 1250, 1682, 1458, 1250, 72.
2. **The first change is always the same square.** For the shape N(1/(1/2 + s) + r + x) with s = a/g and r = b/m, the first t is g m: the determinant of the fixed knot times the
   denominator of r (`clasp_step`, proved in Lean as an identity of the formulas). The table has 3 x 2, 5 x 1, 5 x 1, 5 x 2, 5 x 2, 5 x 2 and 11 x 1. In the seven families with the first change on the varying knot it is
   the determinant of the fixed knot too: 11, 11, 19, 21, 29, 29 and 21 (computed).
3. **Two changes before the end, b is a square.** Let p be an odd prime that divides a once and does not divide b. Then b or -b is a square modulo p, with the same sign for all such p, or p
   divides all determinants of the next stage (`Squared.before_last` has the main step, proved in Lean).
