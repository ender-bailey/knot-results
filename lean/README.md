# Knot proofs checked by Lean

Lean proves here, with no Mathlib:

| Theorem | Statement |
|---|---|
| `signature_bound` | If a diagram can be undone in n crossing changes, its signature is at most 2n in absolute value |
| `P_fails`, `Q_fails` | **Additivity fails for 5_1 with every member of two infinite families**, the two-bridge knots P(n) = (17 - 48n)/48 and Q(n) = (41 - 112n)/112, for every whole number n <= 0. No hypotheses |
| `P_fails_all`, `Q_fails_all` | The same for every whole number n, **if** one theorem of Kanenobu and Murakami (1986) holds, written out in Lean as `KanenobuMurakami` |
| `P_sum`, `Q_sum` | 5_1 # P(n) and 5_1 # Q(n) can be undone in 3 crossing changes, for every whole number n. No hypotheses |
| `P_tangle`, `Q_tangle` | **Any tangle X can take the place of the row of crossings.** If k changes undo the tangle with its ends joined, `tie X`, then 3 + k undo the sum of 5_1 with the knot `PT X` or `QT X`. No hypotheses |
| `P_tangle_fails`, `Q_tangle_fails` | So additivity fails for 5_1 with every such knot that needs 2 changes and has `tie X` unknotted |
| `P_cross_fails`, `Q_cross_fails` | An example that is in neither family: additivity fails for 5_1 with 14a_4513 and with 15a_6341, up to mirror image. No hypotheses |
| `P_beside`, `Q_beside` | **One tangle gives infinitely many partners of 5_1.** If `tie X` is unknotted and X has slope N, additivity fails for 5_1 with `PT X` and n twists beside X for every whole number n <= -1 - N, and with `QT X` for every n <= -N. No hypotheses |
| `P_cross_family`, `Q_cross_family` | **Two infinite families that are not two-bridge knots**: additivity fails for 5_1 with arms 1/2 and 1/3 (of opposite sign) and n twists, for every whole number n <= 5 with P and n <= 6 with Q. No hypotheses |
| `P_cross'_family`, `Q_cross'_family` | The same with arms 1/3 and 1/4, for n <= 11 and n <= 12 |
| `P_pile`, `Q_pile` | **Partners of 5_1 from any row of pieces.** Take six pieces: a crossing of either type (slope -1, 1), arms 1/2 and 1/3 (slope -6, or 6 for the mirror image) and arms 1/3 and 1/4 (slope -12 or 12). Put any number of them side by side in any order. Additivity fails for 5_1 with P around the row if the slopes add up to -1 or less, and with Q around it if they add up to 0 or less. No hypotheses |
| `side_slope`, `Seed.side` | Slopes add up when tangles are put side by side. If each comes undone with its ends joined, so does the row |
| `T_tangle`, `F_tangle` | **The same upper bound for the trefoil and for 4_1.** If k changes undo `tie X`, then 3 + k undo the sum of mirror 3_1 with `RT X`, and the sum of 4_1 with `KT X`, for every tangle X. No hypotheses. `L_tangle` is the same for `LT X`, the second family for 4_1, which has 13a_1475, and `S_tangle` for `ST X`, the third, which has 13a_1295 |
| `T_family`, `F_family`, `L_family`, `S_family` | So 3 changes undo the sums with every member of the infinite families R_n, K_n, L_n and T_n (the first two are published). `T_pile`, `F_pile`, `L_pile` and `S_pile`: the same around any row of the six pieces. No hypotheses |
| `T_tangle_fails`, `T_family_fails`, and the same with `F_`, `L_` and `S_` | Additivity fails for each of these sums **if** the partner needs 3 changes. Lean proves that 3_1 and 4_1 need 1 |
| `L_even`, `K_even`, `R_all` | **The two-bridge families, from one published theorem.** Additivity fails for 4_1 with L_n and with K_n for every even n >= 6, and for mirror 3_1 with R_n for every n >= 7, **if** `OwensDonaldson` holds. That is one statement about all knots, with no family in it. The rest of the lower bound is proved: `Temp.needs_three` turns one finite check of the outside of a row into "needs 3 changes" for every long row |
| `spot_law` | **The step law.** In any diagram with a row of m crossings, white regions below and above it, the Goeritz determinant is a m + b. Changing any crossing outside the row gives a' m + b' with a b' - a' b = 2 t² or -2 t². No hypotheses |
| `P_law`, `Q_law`, `R_law`, `K_law`, `L_law`, `T_law`, `V_law`, `U_law`, `Y_law`, `Z_law`, `W_law` | The numbers a, b and t for the three changes of each known infinite family, for every row. `Squared.last`, `no_last_step`, `Squared.before_last` and `clasp_step` are the consequences in [theory.md](../docs/step-law.md) |
| `norm_law`, `sign_rule`, `norm_law_last` | **The step law for Alexander polynomials.** If twists in a row add k v v^T to a Seifert matrix and a crossing change adds e u u^T, the polynomials are A k + B and A' k + B' with A B' - A' B = -e (x - y)² g(x, y) g(y, x), where t = x/y. No hypotheses on the matrices |
| `fails_7_1_7_1` | **Additivity fails for mirror 7_1 # 7_1.** The sum needs at most 5 changes and the summands need at least 3 each. No hypotheses |
| `fails_5_1_8_2` | **Additivity fails for mirror 5_1 # 8_2.** The sum needs at most 3 changes and the summands need at least 2 each. No hypotheses |
| `fails_5_1_9_20` | **Additivity fails for 5_1 # mirror 9_20**. The sum needs at most 3 changes and the summands need at least 2 each. No hypotheses |
| `fails_5_1_11a_140`, `fails_5_1_12a_541`, `fails_5_1_13a_2116` | **Additivity fails for 5_1 with mirror 11a_140, mirror 12a_541 and 13a_2116**. Each sum needs at most 3 changes and the summands need at least 2 each. No hypotheses |
| `fails_5_1_10_41`, `fails_5_1_11a_174`, `fails_5_1_12a_378`, `fails_5_1_12a_528`, `fails_5_1_14a_10540` | Additivity fails for 5_1 with mirror 10_41, 11a_174, mirror 12a_378, 12a_528 and 14a_10540, **if** that partner needs 2 changes. Lean proves that each sum needs at most 3, 5_1 at least 2 and the partner at least 1 |
| `fails_5_1_9_8` | Additivity fails for 5_1 # mirror 9_8, **if** 9_8 needs 2 changes. Lean proves that the sum needs at most 3 |
| `all_fail` | Additivity fails for 28 more sums mirror A # B, listed in `KnotCert/Table.lean`. No hypotheses |
| `fails_3_1_12a_763` | Additivity fails for mirror 3_1 # 12a_763, **if** 12a_763 needs 3 changes. Lean proves that the sum needs at most 3, 3_1 at least 1 and 12a_763 at least 2 |
| `fails_7_7_9_13` | Additivity fails for 7_7 # 9_13, **if** 9_13 needs 3 changes. Lean proves that the sum needs at most 3, 7_7 at least 1 and 9_13 at least 2 |
| `fails_8_13_9_13` | Additivity fails for 8_13 # 9_13, **if** 9_13 needs 3 changes. Lean proves that the sum needs at most 3 and 8_13 at least 1 |
| `fails_4_1_9_10` | Additivity fails for 4_1 # mirror 9_10, **if** 9_10 needs 3 changes. Lean proves that the sum needs at most 3 and 4_1 at least 1 |
| `needs_of_tinted` | A diagram with a colouring mod p that uses more than one colour cannot show the unknot |
| `Sum_7_1_7_1.unknots` | The sum can be undone in 5 crossing changes |
| `Sum_5_1_8_2.unknots`, `Sum_4_1_9_10.unknots` | Each sum can be undone in 3 crossing changes |
| `Lower.needs_*` | Lower bounds for 3_1 (1), 5_1 (2), 7_1 (3), 8_2 (2), 8_19 (3), 9_1 (4), 9_6 (3), 9_20 (2), 10_2 (3), 10_46 (3), 10_124 (4), 10_134 (3), 12a_763 (2), 4_1 (1), 7_7 (1), 8_13 (1), 9_13 (2), 10_41 (1), 11a_140 (2), 11a_174 (1), 12a_378 (1), 12a_528 (1), 12a_541 (2), 13a_2116 (2), 14a_10540 (1) and their mirror images |

The sequences for 7_1, 8_2 and 9_10 are Brittenham and Hermiller's (arXiv:2506.24088 and
arXiv:2601.18757). The 28 further sums reach the first two by crossing changes. The knots are
KnotInfo's diagrams. 14a_10540 is not in KnotInfo's table, so its diagram is the one in our certificate. The
assumptions about 9_10, 9_13 and 12a_763 are literature results. Those about 9_8 and the
other partners of 5_1 follow from the classification of two-bridge knots with u = 1
([families.md](../docs/families.md)).

## Check it

Needs Lean 4.33.0 and nothing else. From this folder:

    lake build
    lake env leanchecker KnotCert

The build takes about 16 minutes on 4 cores, mostly for the two families, the tangles and the sums. It prints the
axioms used, which are all standard: `propext`, `Quot.sound` and, for the lower
bounds, `Classical.choice`. There is no `sorry` and no `native_decide`.

The largest files need several GB each. With 16 GB, a build from nothing can run out of
memory when they run side by side (error code 137). Run `lake build` again: it keeps
what it has finished.

Install Lean with [elan](https://github.com/leanprover/elan). Where GitHub release
downloads are blocked, conda-forge has it as `lean4`.

## What you still have to trust

- That the rules in `KnotCert/Diagram.lean` (`applyMove`, `change`, `connectedSum`),
  `Layout.fits` in `KnotCert/Colouring.lean`, and `Equivalent` and `Unknots` in
  `KnotCert/Basic.lean` describe planar knot diagrams, Reidemeister moves,
  crossing changes and sums. They are meant to be read.
- Reidemeister's theorem: two diagrams show the same knot exactly when these moves
  connect them. It is classical, and not proved here. The lower bounds need the
  hard direction, that the moves are enough.
- `keepsTogether` asks for proof that removing a two-sided face does not split the
  diagram. For a knot this always holds, since the two halves would be separate
  components. That argument is not in Lean.
- That KnotInfo's PD codes are the knots they are named after.
- For the families: that `conway` in `KnotCert/Conway.lean` draws the two-bridge knots it says.
  SnapPy agrees for n = -4 to 4, mirror image included. That two members of a family are different
  knots is classical (their determinants, |48n - 17| and |112n - 41|, differ) and not in Lean.
- For any tangle: that `IsTangle`, `IsKnot` (both in `KnotCert/Tangle.lean`), `tie`, `PT` and `QT`
  (in `KnotCert/Tangles.lean`) say what their comments say, and `twist` and `beside` in `KnotCert/Twist.lean`. `Slope`
  is only a tool: the families do not mention it. The names 14a_4513 and 15a_6341 come from SnapPy.
- For the partners of 3_1 and 4_1: that `RT`, `KT`, `LT` and `ST` in `KnotCert/Spots.lean` are the knots R(X), K(X), L(X) and T(X) of
  [families.md](../docs/families.md). They are drawn from `results/certificates/family_*.json`. For rows of n = -3 to 4
  crossings their determinants are |104n + 37| and |76n + 33|, as they should be, and |46n - 21| for `LT`, where the row of
  slope n gives L_(-n). For `ST` they are |94n + 41|. SnapPy finds 14a_7385 as R_2, 13a_1475 as L_2 and
  13a_1295 as T_2.
- For rows of pieces: that `side` in `KnotCert/Side.lean` puts two tangles next to each other, and that the knots are different and
  not of the earlier kinds. The second part is classical and not in Lean.
- For the families with arms: that these knots are not two-bridge knots and that they are all different. Both are
  classical and not in Lean.
- For `L_even`, `K_even` and `R_all` only: `OwensDonaldson` in `KnotCert/Crowd.lean`. It combines Owens' refinement of Montesinos' trick
  ([math/0506485](https://arxiv.org/abs/math/0506485), Theorem 3 and Lemma 2.2), the 4-manifold of Gordon and Litherland, and Donaldson's
  theorem. We put these together ourselves, so the wording needs a reader who knows them. `lean/tools/onetheorem.py` tests it against
  KnotInfo up to 10 crossings: all 69 cases with u = |signature| / 2 agree with it.
- For n >= 1 only: the theorem of Kanenobu and Murakami, as stated in `KanenobuMurakami` in
  `KnotCert/Families.lean`. `TwoBridge.lean` proves that no member with n >= 1 passes its test.

- For the step law: that `goeritzDet` in `KnotCert/StepLaw.lean`, with a numbering of the white regions as in `Regions`, is up to sign the determinant of the
  knot, and that this does not depend on the diagram. For the unknot, `unknot_det` in `KnotCert/Unit.lean` proves it: every diagram gives 1 or -1. For other knots both are
  classical and not in Lean. The theorems compare one diagram before and after a change, so only statements about a whole route need this.
- For the law of Alexander polynomials: that rows and crossing changes act on a Seifert matrix in this way, and that the polynomial does not depend on the matrix. Both are classical
  and not in Lean ([theory.md](../docs/step-law.md)).

Lean checks at every step that the diagram is planar and has one component.

## How the signature bound is proved

Read the files in this order:

1. `Forms`, `Inertia`: signature of a quadratic form over the rationals, defined by
   the largest number of orthogonal positive and negative vectors.
2. `Coloured`: the Goeritz form of a coloured diagram, on numbers given to edges
   rather than faces, with Gordon and Litherland's correction.
3. `Reidemeister`, `Triangle`: each move preserves the signature. `Switch`: a
   crossing change alters it by at most 2.
4. `Layouts`, `Transfer`, `Down`, `Bound`: the colouring of a knot diagram is unique
   up to swapping the colours, so the result holds for plain diagrams.
5. `Evaluate`, `Lower`: the bound for given diagrams.

`Tints` holds a second, simpler bound for knots with signature 0. Give each edge a number
mod p, the same on both sides of an overpass, so that at each crossing the two underpass
numbers add up to twice the overpass number (Fox's rule). If every such colouring of a
diagram is constant, the same holds after any Reidemeister move. It holds for the round
unknot, so one colouring that is not constant shows that the knot needs at least 1 change.

## How a whole family is proved

A family has a row of crossings of any length. `Families.lean` holds the statements. The proof is
in these files, in this order:

1. `Good`, `Rows`, `Grow`: if a diagram is planar with one component, it stays so when one
   crossing of a row becomes three.
2. `Template`, `Open`, `Chain`: a `Temp` is a diagram with a gap, and `fill` puts a row in. Moves
   and crossing changes that do not touch the row work for every row of the same parity as soon as
   Lean has checked them for the shortest one. At the end the row closes up on itself, and `kinks`
   removes it one crossing at a time, by induction.
3. `Lowers`: the signature bound for the shortest row holds for all longer rows of the same parity.
4. `Quick`, `Single`: a faster check that a diagram is planar with one component, proved correct.
5. `Conway`: the definition of the two-bridge knots.
6. `FamilyP*`, `FamilyQ*`: the generated certificates, with 216 and 249 steps. Each is checked for
   both kinds of crossing in the row and both parities, which covers every n but the few where the
   row has at most one crossing. Those have their own steps.
7. `TwoBridge`: the arithmetic for n >= 1.

To write the certificates again:

    python lean/tools/family.py P Q

The routes in `results/certificates/lean_family_*.json` come from `boxwalk` with its option
`sealed`. Finding them is a random search, but Lean checks every step.

## How the step law is proved

`Det` builds determinants of whole-number matrices and Cramer's rule, and proves the law for matrices (`step_law`). `StepLaw` turns diagrams into
matrices. `Chio` computes determinants without division, `Stage` checks a given diagram, and `StepTable` holds the fifteen families, written by `lean/tools/steps.py`. `NormLaw` has the law for Alexander polynomials.
`Fill` follows the Goeritz matrix through the Reidemeister moves, and `Unit` proves with it that every diagram of the unknot has determinant 1 or -1 (`unknot_det`) and what this means
for the last change of a route (`last_change`).

## How any tangle is proved

No move of the proof may touch the tangle, and the diagram must stay planar with one component whatever the
tangle is. In this order:

1. `Cycles`: closed walks, and what happens when a walk through one part is replaced by another.
2. `Tangle`, `Seal`: a `Temp` with a tangle in its gap (`plug`), and a finite check (`Ways.seals`) that looks only at
   the template: how its strands join the four ends, and which regions meet the gap.
3. `Split`, `Glue`: if one template that passes the check gives a planar knot diagram with X, so does every other of
   the same kind. There are two kinds: strands that go around the tangle, and ends joined as in `tie`.
4. `Carry`, `Apart`: moves and crossing changes that keep away from the tangle, and the last step, where two strands
   are pulled apart and the kind changes.
5. `TangleP*`, `TangleQ*`: the generated certificates, with the same routes as for rows. `Tangles` has the theorems,
   `Examples` the example.
6. `Rule`: the slope of a tangle, and the lower bound. The Goeritz form of the whole knot splits into that of `tie X`,
   with signature 0, and that of the outside with a square added, counted -slope times. So a finite check of the outside
   is enough for every tangle.
7. `Twist`: a crossing beside the tangle changes the slope by 1 and leaves the rest as it was. `Slopes` puts this together,
   and `Arms` has the four families.

8. `Side`, `Pile`: any tangle beside another one. The white regions above and below run through both, so the slopes add up. The
   ends of a piece at the right end of a row can be joined and the piece undone without looking at the rest.
9. `TangleT*`, `TangleF*`, `TangleL*`, `TangleS*`, `Spots`: the certificates and theorems for the partners of 3_1 and 4_1. Here the two regions
   beside the tangle grow together in the very last move, so there is no kink and no extra crossing beside the gap.

10. `Lattice`, `Room`, `Crowd`, `Needs3`, `Three`: why L_n, K_n and R_n need 3 changes, from `OwensDonaldson`. `Lattice` takes a chain of
   vectors of square 2 and its coordinates out of a lattice, for every length. `Room` is a finite search for vectors with given products, with
   a proof that it misses nothing. `Crowd` links both to the Goeritz form of a knot with a row of crossings. `Needs3` is generated.

To print the evidence for the outsides and for the slopes of the two tangles:

    python lean/tools/slope.py

To write the certificates again:

    python lean/tools/tangle.py P Q
    python lean/tools/spot.py T F L S

    python lean/tools/crowd.py

The routes for `spot.py` come from `lean/tools/spotroute.py`. It starts from any file that
`python -m knotknower.spot --out FILE` writes, so a new family needs an entry in the list at the top of `spot.py` and a few
lines like those in `Spots.lean`.

## Make another certificate

An upper bound for a sum:

    g++ -O2 -std=c++17 -o /tmp/movepath lean/tools/movepath.cpp
    python lean/tools/certify.py /tmp/movepath "5_1 # 8_2"

`movepath` searches every diagram up to a size limit. For longer paths, use random
walks from both ends, which is how the 7_1 certificate was made:

    g++ -O2 -std=c++17 -o /tmp/movewalk lean/tools/movewalk.cpp
    python lean/tools/certify.py /tmp/movewalk "7_1 # 7_1"

The sequence must be in `knotknower/published.py`. The tool fills the gap between
SnapPy's steps, which only say that two diagrams show the same knot, with explicit
Reidemeister moves. Lean checks its output, so the tool need not be trusted.

An upper bound from diagrams of your own, given as PD codes in a JSON file:

    python lean/tools/from_diagrams.py results/certificates/lean_3_1_12a_763.json

Large diagrams make Lean slow. `shrink.py` finds smaller ones and writes the JSON file. Build
`changewalk.cpp` and `pairwalk.cpp` like `movewalk` first:

    python lean/tools/shrink.py results/certificates/sum_5_1_12a_541.json 0 60

`pairwalk` shrinks a diagram and keeps the crossing to change, and always gives something.
`changewalk` looks for new diagrams in which one change does the same job.

Long certificates are spread over several files, `Sum_X_1`, `Sum_X_2` and so on, because
Lean needs over 12 GB for one large file.

The 28 further sums in `KnotCert/Table.lean` were made the same way. Each is one crossing change away from a finished one.

Lower bounds from the signature or, where that gives nothing, a colouring:

    python lean/tools/lower_bound.py 3_1 5_1 7_1 8_2 8_19 9_1 9_6 9_20 10_2 10_46 10_124 10_134 12a_763 4_1 7_7 8_13 9_13 10_41 11a_140 11a_174 12a_378 12a_528 12a_541 13a_2116 14a_10540

This rewrites `KnotCert/Lower.lean`, and the other files need all of these knots. For
a diagram that is not alternating, the bound it finds can be lower than the
signature allows. It prints each bound.
