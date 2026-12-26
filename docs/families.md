# The families, with proofs

Every statement here is about the unknotting number u, the fewest crossing changes that undo a knot. K and J are *partners* if
u(K # J) < u(K) + u(J). Nobody outside this project has checked these arguments. Labels: **proved in Lean**, **proved** (on paper, by us or by the
source given), **computed** (by the script given). [README.md](../README.md) has the table of results and what is and is not new.

Conventions: [a, b, c, ...] is the continued fraction a - 1/(b - 1/(c - ...)). p/q names the two-bridge knot N(p/q), up to mirror image. A family has a row of n
crossings in one place, the *free spot*. X is any tangle put there instead, and D(X) is the closure of X that undoes a row of twists.

`python check_all.py`, from the top folder, repeats the computer checks for every family.

## Result: two infinite families of partners of 5_1

For every integer n take the two-bridge knots

- P_n = [n, 3, 6, 3] = (48n - 17)/48
- Q_n = [n, 3, 4, 4, 3] = (112n - 41)/112

mirrored so that their signature is opposite to that of 5_1.

**For every integer n, u(5_1 # P_n) <= 3 and u(5_1 # Q_n) <= 3, while u(5_1) = 2, u(P_n) >= 2 and
u(Q_n) >= 2. So additivity fails for all of them.** No outside values of u are needed.

| n | -3 | -2 | -1 | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|---|---|---|
| P_n, up to mirror | 13a_2281 | 12a_521 | 11a_140 | 8_2 | 9_8 | 11a_174 | 12a_378 | 13a_2700 |
| Q_n, up to mirror | 14a_10253 | 13a_2116 | 12a_541 | 9_20 | 10_41 | 12a_528 | 13a_1869 | 14a_10540 |
| Size of the signature | 4 | 4 | 4 | 4 | 2 | 2 | 2 | 2 |

- The published partner is P_0 = 8_2.
- The determinants |48n - 17| and |112n - 41| are different for different n, so each family has infinitely many knots.

**Checked in Lean:** 3 changes are enough for every n, and additivity fails for every n <= 0, with nothing assumed. For n >= 1 the failure
assumes the theorem of Kanenobu and Murakami. See [lean/README.md](../lean/README.md).

### Why it holds

**Upper bound (computed, for all n at once).** Two certificates:
[family_5_1_8_2.json](../results/certificates/family_5_1_8_2.json) for P and
[family_5_1_9_20.json](../results/certificates/family_5_1_9_20.json) for Q. Each starts from a
diagram of the sum with one crossing to change and one that stands for a row of m crossings.

- To cover every m, we put a circle around the row. Adding two crossings is a surgery on that circle.
  If two links of knot and circle are the same, so are the knots for all even m, or all odd m.
- SnapPy finds that match, with meridians and longitudes kept, for m = 0 and m = 1. The match
  is exact, not a rounded number. After the last change, knot and circle come apart, so the knot is
  trivial for every m.
- For P the same three diagrams serve both parities. For Q the even and the odd rows take different
  routes, through 11a_149 and 10_91. There, row m belongs to n = 1 - m.
- Re-check in seconds: `python -m knotknower.family results/certificates/family_5_1_9_20.json`.
- P was also confirmed by a second program: Regina finds sequences of its own for both parities.
  For Q, Regina found the sequences and SnapPy checked them.

**Lower bound for n <= 0 (proved).** Write the fractions with even entries only:

| | P_n | Q_n |
|---|---|---|
| n odd | [n - 1, -2, -2, 4, -2, -2] | [n - 1, -2, -2, 2, -2, -2, -2, 2] |
| n even | [n, 2, -2, -2, -2, -2, -2, 2] | [n, 2, -2, -2, -2, 2, -2, -2] |

A two-bridge knot bounds a chain of twisted bands with these entries. Its symmetrised Seifert matrix has them
on the diagonal and +-1 next to it. All entries have size at least 2 when n < 0, so the signature is the number of
positive entries minus the number of negative ones, which is -4 in all four cases. P_0 = 8_2 and
Q_0 = 9_20 have -4 too. A signature of size 4 needs two changes.

**Lower bound for n >= 1 (proved, by hand; also computed for |n| <= 3000).** By
Kanenobu and Murakami (Proc. AMS 98, 1986), the two-bridge knot p/q has u = 1 exactly when there are
coprime s, t > 0 with 2st = p +- 1 and 2s² = +-q or +-1/q modulo p. Since (2s²)(2t²) = 1 modulo p, we may
take s <= t, so 2s² <= p + 1. For Q_n, with p = 112n - 41 and q = 112:

1. *2s² = +-112 mod p.* For p > 112 this means 2s² = 112 or 2s² = p - 112. But 56 is not a square and
   p - 112 is odd. The one smaller case, Q_1 = 10_41 with p = 71, was checked directly.
2. *224s² = +-1 mod p.* Then 224s² = jp + e with e = +-1 and 0 < j <= 113. Modulo 112 this forces j = 41, e = 1
   or j = 71, e = -1, so 2s² = 41n - 15 or 2s² = 71n - 26. As s divides 56n - 20 or 56n - 21, it also divides
   20 or 21 in the first case, and 36 or 35 in the second. None of those s gives a whole number n.

For P_n, with p = 48n - 17 and q = 48, the same steps give 2s² = 17n - 6 with s dividing 8 or 9, or
2s² = 31n - 11 with s dividing 16 or 15. Again no s fits, and P_1 = 9_8 with p = 31 was checked directly.

`knotknower/twobridge.py` runs the criterion itself. It agrees with KnotInfo on all 714 two-bridge knots
listed there, and finds no n with |n| <= 3000 where u = 1.

**u(P_n) = u(Q_n) = 2 for every n (proved).** Other fractions of the same knots are P_n = [n, 3, 5, -1, 2] and
Q_n = [n, 3, 4, 3, -1, 2]. One crossing change turns the -1 into 1, and both become [n, 3, 3] = (8n - 3)/8. That knot has
u = 1 by the criterion above, with s = 2 and t = 2n - 1: 2st = p - 1 and 2s² = 8 = q. So 2 changes are enough. This was not
needed for the failures, which only use u >= 2.

### The exact value for the sums

The sum of two nontrivial knots needs at least 2 changes (Scharlemann 1985, Unknotting number one knots are prime), so each
u(5_1 # P_n) and u(5_1 # Q_n) is 2 or 3.

**It is exactly 3 for P_n with n = 4 mod 5 and for Q_n with n = 3 mod 5 (proved, and computed from diagrams for |n| <= 16).** So
infinitely many sums save exactly one change. The smallest cases are P_-1 = 11a_140 and Q_-2 = 13a_2116.

1. Those are the n for which 5 divides p. The double branched cover of the sum then has two summands at the prime 5, of
   orders 5 and 5^v. Two is as many as 2 changes allow.
2. If 2 changes were enough, the cover would be surgery on two curves with matrix Q/2, where Q is a 2 x 2 integer matrix with
   |det Q| = 5p, and 2Q^-1 would present the linking form, up to sign
   (Lickorish; see [Stoimenow](https://arxiv.org/abs/math/0405076) and
   [Owens](https://arxiv.org/abs/math/0506485)). Over the 5-adic integers Q is diag(5a, 5^v b), so
   ab = +-p/5^v up to squares. That is the class of the linking form.
3. The covers are L(5, 1) and L(p, q), so the class of the form is also 1 times q(p/5^v).
4. Signs do not matter, as -1 is a square mod 5. So q would be a square mod 5. But q is 48 = 3 or
   112 = 2 mod 5, and neither is.

The argument works for any two-bridge p/q with 5 | p and q = 2 or 3 mod 5: its sum with 5_1 needs at least 3 changes.
In code: `twobridge.needs_three_with_5_1`. The tests compare it with the linking form computed from diagrams.

For the other n nothing we have rules out 2. That means little, and so does this: a short search for 2 changes (one run of 50 seconds each) found none for 8_2, 9_20,
9_8, 10_41, 11a_174, 12a_378, 12a_521 and 12a_528.

### Other knots in place of 5_1

**If 5_1 lies on a shortest route from K to the unknot, then K also fails to add with every P_n and Q_n
(proved from the above).** Go from K to 5_1 in u(K) - 2 changes, then use the 3 changes for the sum:

u(K # P_n) <= u(K) + 1 < u(K) + 2 <= u(K) + u(P_n), with the right choice of mirror images.

- This holds for **every torus knot except the trefoil** (and the unknot). Brittenham and Hermiller show that 7_1 lies on a
  shortest route for all torus knots but T(2,3), T(2,5) and T(3,4) ([Corollary 2.1](https://arxiv.org/abs/2506.24088)), and
  7_1 becomes 5_1 in one change. For T(3,4) = 8_19 the step to 5_1 is in
  [their second paper](https://arxiv.org/abs/2601.18757), Section 3.
- The argument (Gordian adjacency) is theirs too. What is new is only the pair of families it is applied to.

## Any tangle in the free spot

The families are one slice of something larger. In P_n = [n, 3, 6, 3] and Q_n = [n, 3, 4, 4, 3] the row of n twists sits in a ball. Put
any tangle X with two strands there instead, and call the knots P(X) and Q(X). Let D(X) be the closure of X that
undoes a row of twists, so D(n) is the unknot.

**For every tangle X for which P(X) is a knot, three crossing changes turn 5_1 # P(X) into D(X), and the same for Q. So
u(5_1 # P(X)) <= 3 + u(D(X)).** If D(X) is the unknot, 3 changes are enough. **Proved in Lean with nothing assumed**
([lean/README.md](../lean/README.md)). The proof below is a second, independent one that rests on SnapPy.

**When does it fail?** Suppose D(X) is the unknot. Then there is a whole number N(X) such that P(X) has the determinant, the signature and
the linking form of P_N, and Q(X) those of Q_N (proof below). A row of n twists has N = n, and adding one twist to X adds 1 to N. So:

- **If D(X) is the unknot and N(X) <= 0, then 5_1 fails to add with P(X) and with Q(X).** Signature 4 gives u >= 2, with no outside values.
  Every X with D(X) trivial gets there after enough negative twists.
- **If also N = 4 mod 5 for P, or N = 3 mod 5 for Q, the sum needs exactly 3 changes.** The proof for P_n and Q_n only uses the
  linking form.

**How many are there?** The double cover of such an X is the exterior of a strongly invertible knot in the 3-sphere, and every
strongly invertible knot arises (Montesinos). So each strongly invertible knot J gives two infinite families of partners of 5_1. Their double
covers are the surgeries on J with slopes (48N - 17)/48 and (112N - 41)/112, up to sign. P_n and Q_n are the case J = unknot.

**Example: torus knots T(a, a + 1), a >= 2.** Take for X n twists next to the arms -1/a and 1/(a + 1). Then N = n - a(a + 1), and P(X) and
Q(X) are Montesinos knots with three arms.

- The double covers have three exceptional fibres, for P(X) of orders a, a + 1 and |48n - 17|. So these knots are prime, not
  two-bridge, and all different.
- The smallest are 14a_1694 and 14a_4513 from P (a = 2, n = 0 and 1), and 15a_6341 and 15a_25968 from Q (a = 2).
- Twelve pairs of arms with n from -2 to 2 were run through the three changes for P one by one. All 60 ended at the unknot.
- The rule for determinant and signature also held for 24 tangles cut out of table knots, with random twists added, in both families.

**The rule for N <= 0 is proved in Lean too**, for every X and with nothing assumed, with a simpler argument than the one below
([lean/README.md](../lean/README.md)). Lean also has four infinite families that are not two-bridge knots: P and Q with the arms 1/2, 1/3 or
1/3, 1/4 and a row of twists in the free spot.

### Proof that every tangle works

Let E1 -> E1', E2 -> E2', E3 -> E3' be the three changes, seen on the outside of the ball. We need E1' = E2 and E2' = E3 as
tangles, up to a half turn of the ball, and E3' to be the trivial tangle with closure D. Two outsides that agree for
one X need not agree for all, as a map between the knots could move the ball. So we pick X well.

1. **The filler.** X0 is the outside of a crossing of 11a_266. Its double branched cover is hyperbolic with volume 8.636, and all
   its symmetries act on the boundary torus as +1 or -1.
2. **The outsides are small.** The double covers of E2 and E3 have triangulations with 4 and 3 tetrahedra, so their
   hyperbolic pieces have volume at most 4.1 together (Gromov). They have homology Z and are not solid tori, so the
   boundary torus is incompressible.
3. **One comparison.** SnapPy matches E1' + X0 with E2 + X0, and E2' + X0 with E3 + X0, keeping meridian and longitude. The match
   lifts to the double covers and respects their JSJ pieces. The cover of X0 is the only piece with volume over 4.1, so it goes to
   itself, and the ball goes to the ball (up to isotopy, which can be chosen to respect the strands: Bonahon and Siebenmann).
4. By 1, the map keeps every slope on the boundary of the ball. So it is a half turn there, and the outsides agree. A half turn of X does
   not change which closure is D.
5. **The end.** The double cover of E3' is a solid torus, so E3' is a trivial tangle (Lickorish 1981). Since every row of twists ends at the
   unknot, its closure is D.
6. **The start.** The cover of E1 has group Z * Z/5, so E1 is a trivial tangle with a knot of determinant 5 tied in. The rows of twists
   show that this knot is 5_1 and that the rest is the outside of P.

`python -m knotknower.ball FILE` checks 1 to 6 in 10 seconds (`tests/test_ball.py` tests the check). FILE is `family_5_1_8_2.json` for P and
`family_5_1_9_20_one_route.json` for Q, in `results/certificates/`. The numbers in 2 and 6 are the same for both. The steps that use theorems
were written by us and need an outside reader. Volumes are floating point here, with a wide margin.

The one-route file also replaces the two routes for Q above: its three diagrams serve even and odd rows alike.

### Proof of the rule for N

1. The outside of the ball in P(X) is a trivial tangle, so the double cover of P(X) is a solid torus glued to the double cover of X. The
   same holds for D(X), whose double cover is the 3-sphere. So the cover of X is the exterior of a knot J there.
2. N is the row of twists for which the cover has the same null-homologous slope as X. It is a whole number because
   that slope meets the slope of D once.
3. So the cover of P(X) is a surgery on J with the slope that gives the cover of P_N on the unknot. Determinant and linking form depend only on
   the slope.
4. For the signature, take the Gordon-Litherland formula on checkerboard surfaces. By Wall's formula the signature of a glued
   4-manifold is the sum for the two parts plus a term that depends only on the null-homologous slopes. The strands of X run in opposite
   directions through the disc in both P(X) and D(X), so the correction terms from X agree too. Compare X with the row N, in P and in D:
   the signature of P(X) minus that of D(X) equals that of P_N minus that of D(N). Both closures D are unknots, so P(X) and P_N have the same
   signature.

### What this is good for

- D(X) can be any knot K'. Then P(X) fails with 5_1 as soon as u(P(X)) >= 2 + u(K').
- As before, every torus knot except the trefoil can take the place of 5_1.
- **The published trefoil family has the same freedom (computed).** Let R(X) be the partner of the trefoil in
  [arXiv 2611.29233](https://arxiv.org/abs/2611.29233) with X in place of the row. Then u(3_1 # R(X)) <= 3 + u(D(X)). We rebuilt their
  diagrams from Section 5A, and `ball.py` accepts them (`family_3_1_10_6.json`). To get failures one also needs u(R(X)) >= 3.
  The authors prove that for rows of twists. We extend it to infinitely many other X in the next section.
- **The published family for 4_1 has it too (their proof).** See below.
- It explains why 10_21 and the like did not come undone this way: rational X with D(X) trivial are only the whole numbers n.

## New partners of the trefoil

The published partners R_m of the trefoil are two-bridge knots with determinant 104m + 37. With a tangle X in place of the row we get R(X),
and 3 changes undo 3_1 # R(X) if D(X) is the unknot. So the sum fails to add as soon as u(R(X)) >= 3.

**Theorem.** Let D(X) be the unknot, N = N(X), and J the knot whose exterior is the double cover of X, so that the double cover of R(X) is
surgery on J with slope (104N + 37)/104. Suppose that N = 4 or N >= 6, and that J can be undone by changing only negative crossings to
positive ones. Then u(R(X)) >= 3, and **additivity fails for 3_1 # R(X)**.

**Example: infinitely many partners that are not two-bridge knots.** Let X be a row of n crossings beside the arms -1/a and 1/(a + 1), with
a >= 2. Then J is the negative torus knot T(a, a + 1) and N = n - a(a + 1). So every n = a(a + 1) + 4 and every n >= a(a + 1) + 6 gives a
failure. R(X) is a Montesinos knot with three arms, of orders a, a + 1 and 104n + 37. So it is not a two-bridge knot, and different (a, n) give different
knots. For each fixed N, all these knots have the same determinant. The smallest we built has a = 2, N = 4, determinant 453 and a diagram
with 27 crossings.

As in the paper's Corollary 4B.1, the trefoil can be replaced by any nontrivial positive braid knot, up to mirror image.

### Proof of the lower bound

This is the proof in Section 3A of arXiv 2611.29233 with one step added.

1. R(X) has signature of size 4, by the rule for N. (We proved the rule for P and Q. The same steps apply here, and 28 of 28 diagrams with a = 2, 3, 4
   agree.) Let H be R(X) or its mirror image, with double cover S = surgery on J with slope +(104N + 37)/104.
2. If u(H) = 2, S bounds a simply connected positive definite W of rank 4, whose basis has two orthogonal vectors of square 2 (Owens).
3. **For the unknot in place of J**, -S bounds the positive definite plumbing G = (2, ..., 2, 4, 6, 2, 2, 3) with N - 1 leading twos. The paper shows that
   G + W has no embedding in the diagonal lattice of rank N + 8 if N = 4 or N >= 6. With Donaldson's theorem this rules out W.
4. **The added step.** -S is surgery on the mirror image J' of J with slope -(104N + 37)/104. J' comes from the unknot by changing k negative crossings to
   positive ones. Each such change is a 2-handle with framing +1 along a circle that has linking number 0 with the knot. So it keeps the slope, and adds
   a summand <1> to the form. Hence -S bounds a positive definite manifold with form G + <1>^k.
5. By Donaldson, G + <1>^k + W embeds in the diagonal lattice of rank N + 8 + k. The only vectors of square 1 there are the unit vectors up to sign, so the
   k summands <1> split off, and G + W embeds in rank N + 8. That contradicts 3.
6. A negative torus knot has a diagram with only negative crossings, and changing some of them gives the unknot.

For the example, the surgery on T(a, a + 1) with slope p/q has a third fibre of order |p - a(a + 1)q|, or p + a(a + 1)q for the negative torus knot.
The arm has 104n + 37 = p + 104a(a + 1), which is the negative one.

### Checks

`python -m knotknower.trefoil` computes the correction terms of S from a plumbing and applies Owens' obstruction (`tests/test_trefoil.py`).

| Knots | N where 2 changes are ruled out, out of 0 to 9 |
|---|---|
| Published R_m, N = m | 2, 4, 6, 7, 8, 9 |
| a = 2, this family | 2, 4, 6, 7, 8, 9, with the same correction terms as R_N |
| a = 2, mirror tangle (positive torus knot) | 8, 9 of the four values 6 to 9 that we could compute. Other correction terms |

- The first row is what the paper proves. The second agrees with the theorem. The third shows that the condition on J matters for this method.
- N = 2 needs the correction terms, so we claim it only for a = 2.
- **Not known:** what happens for N = 0, 1, 3 and 5. This method does not decide those.
- **How new:** the method is the paper's, and the same authors already used arms 1/2 and -1/3 to get partners of **4_1** that are not two-bridge knots (next
  section). The step with <1> is a standard trick. We have not found such partners of the trefoil in the papers we read. The proof was written by us and
  needs an outside reader. The bound of 3 changes is proved in Lean.

### The same for 4_1

[arXiv 2603.07955](https://arxiv.org/abs/2603.07955) proves that 4_1 fails with the two-bridge knots K_k = (76k + 33)/(23k + 10) for even k >= 0. Its proof
works for any tangle X in the free spot. Call the result K(X). The double cover of K(X) is surgery on J with slope (76N + 33)/76.

**Theorem.** If D(X) is the unknot, N(X) is even and at least 0, and J can be undone by changing only negative crossings, then u(K(X)) >= 3 and
**u(4_1 # K(X)) is exactly 3**. So additivity fails.

- **Proof.** Their Lemma 5E.1 and Proposition 5E.2 rule out 2 changes for K_N and 4_1 # K_N by counting coordinates in a positive definite form. By steps 4 and
  5 above, J only adds summands <1>, which split off again.
- **Example.** The same tangles as above, with n = N + a(a + 1): infinitely many Montesinos knots for each even N >= 0 and all a >= 2.
- **What was known:** Remark 5E.3 there has the arms 1/2 and -1/3 with a row of k. That is a = 2 for the mirror tangle, where J is the *positive* trefoil and
  N = k + 6. Our condition on J leaves that case out, and they prove it with another form. So partners of 4_1 that are not two-bridge knots are theirs. We add the
  condition on J, and with it every a.
- **Check:** for a = 2 and N = 0, 2, 4, 6, 8 the correction terms rule out 2 changes, as for K_N. For the mirror tangle and N = 8 (k = 2) they agree with
  Remark 5E.3. They also rule out 2 changes at N = 6 (k = 0), which the remark leaves out.

## A second family of partners of 4_1

**L_n = (46n + 21)/(11n + 5) = [n, 2, 5, 4]**, here with all signs plus: a + 1/(b + 1/(c + ...)).

| Statement | How sure |
|---|---|
| u(4_1 # L_n) <= 3 for every whole number n, and for every tangle X in the place of the row, if D(X) is the unknot | computed: `family.py` and `ball.py` accept [the certificate](../results/certificates/family_4_1_13a1475.json) |
| The same for n = -7, -6, -5, -4, -3, -2, 1, 2, 5, 6, 8 and 10 one by one: SnapPy names the two parts of the sum, and each change leads to the next stage and at last to the unknot | computed, without the family argument |
| **u(L_n) >= 3 for every even n >= 6, so all these sums fail to add.** The sum needs exactly 3 | proof below, with a finite list from a computer. It uses theorems of Owens and Donaldson |
| u(L_n) >= 3 for n = 2 and every even n from 6 to 200 | computed another way, with Owens' obstruction and correction terms. The same code gives 3 for 9_10 and 13a_2290 |
| n = 4 (determinant 205) | open: the obstruction does not rule out 2 |

- **The smallest member is L_2 = 13a_1475**, two-bridge, 13 crossings, signature 4. u(13a_1475) = 3 is published ([Gebel and Prangley](https://arxiv.org/abs/2608.25256)). Others: L_0 = 9_4, L_1 = 12a_1165, L_-1 = 10_3, for which we make no claim.
- **Not the published family.** K_k has determinants 76k + 33. Its members with failing sums start 33, 185, 337, and ours start 113, 297, 389.

### Proof that L_n needs 3 changes

Same method as for the published families ([2603.07955](https://arxiv.org/abs/2603.07955), [2611.29233](https://arxiv.org/abs/2611.29233)). Let n >= 6 be even. S is the double cover of L_n, with the orientation for which the steps below make sense.

1. The signature has size 4. If u(L_n) = 2, then S bounds a positive definite W of rank 4 with a basis x1, x2, f1, f2, where x1 and x2 are orthogonal with square 2, and f_i.x_j is 1 for i = j and
   0 otherwise (Owens).
2. -S bounds the positive definite chain G = (2, ..., 2, 4, 2, 2, 2, 2, 5) with n - 1 twos in front. The spin correction term, from the signature, says that this is the right orientation.
3. By Donaldson's theorem G + W embeds in the standard lattice of rank n + 9.
4. The twos in front are e1 - e2, e2 - e3 and so on, in n coordinates. A vector orthogonal to all of them is constant there. The 4 is constant on the first n - 1 of them, so it is 0 there, since n - 1 > 4.
   It uses the last one and three more coordinates. The other vectors have square at most 5 < n, so they are 0 on all n.
5. What is left does not depend on n: vectors of square 3, 2, 2, 2, 2, 5 in a chain in rank 9. There are three ways up to symmetry.
6. x1 and x2 are 0 on the n coordinates too, so they are of the form a +- b in the same rank 9. They can't use the same two coordinates, or f1.x1 and f1.x2 would be both odd or both even. In none of the three ways
   is there room for two such vectors.

**The sum:** the same steps with a second chain (2, 3) for 4_1 rule out 2 changes for 4_1 # L_n. So u(4_1 # L_n) = 3 for every even n >= 6.

`python -m knotknower.plumbing 46 21` prints the list. Controls in `tests/test_plumbing.py`: it also gives 3 for the published K_n and R_n, and it does **not** give 3 for the partners P and Q of 5_1, which
need only 2.

**Any tangle X.** Write L(X) for the knot with X in place of the row. If D(X) is the unknot, N(X) is even and at least 6, and J can be undone by changing only negative crossings, then u(L(X)) >= 3 and
u(4_1 # L(X)) = 3. The proof is the one for [K(X)](#the-same-for-4_1), with slope (46N + 21)/46. For each a >= 2, the arms -1/a and 1/(a + 1) with n = N + a(a + 1) give Montesinos knots, so there are infinitely
many more partners of 4_1 that are not two-bridge. Checked: determinant and signature for a = 2, 3 and N = 2, 6, and Owens' obstruction for a = 2 and N = 2, 6, 8 (`tests/test_trefoil.py`).

For n = 4 the vector 4 can be (1, 1, 1, 0) on the coordinates of the twos, so step 4 fails.

### A third family, T_n

**T_n = N(1/2 - (55n + 24)/(16n + 7))**, a two-bridge knot of determinant 94n + 41.

Everything said about L_n holds for T_n, with the same checks:

- u(4_1 # T_n) <= 3 for every n, and for every tangle X with D(X) trivial ([certificate](../results/certificates/family_4_1_13a1295.json)). Members n = 2, 6, 8, -2 and -5 were also checked one by one.
- **u(T_n) >= 3 and u(4_1 # T_n) = 3 for every even n >= 6**, by the proof above with the chain (2, ..., 2, 4, 2, 2, 4, 2, 3). It has eight embeddings, and none leaves room.
- n = 2 (13a_1295) needs 3 by Owens' obstruction, and so do n = 6, 8, 10 and 12. n = 4 is open again.
- With arms -1/a and 1/(a + 1) and a row it gives more partners that are not two-bridge.


### A fourth family, G_n

**G_n = (124n - 47)/(29n - 11)**, a two-bridge knot of determinant 124n - 47.

- 3 changes undo 4_1 # G_n for every whole number n, and 4_1 # G(X) for every tangle X with D(X) trivial ([certificate](../results/certificates/family_4_1_15a71350.json), 19, 19 and 15 crossings). We checked twelve members one by one.
- **G_n needs 3 changes, so the sum fails, for every even n >= 4.** Owens' obstruction covers n = 4, 6 and 8, and the lattice proof every even n >= 8 (`python -m knotknower.plumbing 124 77 --odd`, which counts n from one lower;
  the chain after n - 2 twos is 3,3,3,2,2,5). From n = 8 on the sum needs exactly 3.
- The smallest failing member is G_4 = 15a_71350. G_2 = 13a_1867 has 2 or 3 in KnotInfo.
- Its determinants are not in the four closest papers as those of a partner of 4_1.

## Families of partners of 6_2, 7_6, 7_7 and 8_13

In every row 3 changes undo the sum for every whole number n, and for every tangle X in the free spot with D(X) trivial.

| Fixed knot | Partner, two-bridge | The partner needs 3, so the sum fails, for | Smallest failing members | Certificate |
|---|---|---|---|---|
| 6_2 | V_n = (60n + 13)/(23n + 5) | every odd n >= 3 | 13a_2697 | [file](../results/certificates/family_6_2_13a2697.json) |
| 6_2 | U_n = (60n - 23)/(13n - 5) | every even n >= 4 | 13a_4293 | [file](../results/certificates/family_6_2_13a4293.json) |
| 6_2 | Y_n = (30n + 13)/(7n + 3) | n = 2 and every even n >= 6 | **11a_144**, then one with 15 crossings | [file](../results/certificates/family_6_2_11a144.json) |
| 7_6 | V_n, the same knots | every odd n >= 3 | 13a_2697 | [file](../results/certificates/family_7_6_13a2697.json) |
| 7_7 | W_n = (100n + 37)/(27n + 10) | every even n >= 0 | **9_13**, 13a_2125 | [file](../results/certificates/family_7_7_9_13.json) |
| 7_7 | Z_n = (100n - 27)/(37n - 10) | every even n >= 4 | 14a_10140 | [file](../results/certificates/family_7_7_14a10140.json) |
| 8_13 | W_n, the same knots | every even n >= 0 | **9_13**, 13a_2125 | [file](../results/certificates/family_8_13_9_13.json) |
| 8_13 | Z_n, the same knots | every even n >= 4 | 14a_10140 | [file](../results/certificates/family_8_13_14a10140.json) |

- **Partners are shared:** V_n belongs to both 6_2 and 7_6, and W_n and Z_n to both 7_7 and 8_13.
- **Upper bound:** `family.py` and `ball.py` accept every certificate. For each family about ten members were also checked one by one: SnapPy names both parts of the sum, and each change leads to the next stage
  and at last to the unknot.
- **Lower bound:** Owens' obstruction for the first few members, up to n = 12 or more, and the proof for [L_n](#proof-that-l_n-needs-3-changes) with other chains for all n from 9 (V), 8 (U) or 6 (Y, W) on. The chains after the twos are 6,3,3,2 (V, for odd n), 4,2,2,5 (Y),
  4,4,2,3,2,2 (W), 3,3,3,5 (U, with n - 2 twos), and 3,2,3,2,4,3 (Z, with n - 2 twos). For Z the proof starts at n = 8. u = 3 was known for 9_13 (Owens) and for 11a_144, 13a_2125, 13a_2697 and 13a_4293 ([Gebel and Prangley](https://arxiv.org/abs/2608.25256)).
- **Signs:** the signature of the partner is 4 in size. That of 6_2 or 7_6 is 2 with the opposite sign, and 7_7 and 8_13 have 0.
- **The sum** needs 2 or 3 changes. We have not ruled out 2.
- **Undecided or no failure:** Y_4 = 13a_4275 (2 or 3 in KnotInfo). V_1 = 11a_182 and U_2 = 11a_177 have u = 2.
- **A side condition:** in the check for any tangle, no sphere may split the outside of the spot. Homology does not show that for Z, and for 7_7 one outside is not hyperbolic either. `ball.py` finds a
  triangulation with ideal vertices only, in which no vertex normal surface has positive Euler characteristic. Then no normal surface is a sphere, so nothing splits (Kneser). All certificates of this page pass this test.

## A second two-bridge family for the trefoil

S_n = (224n + 97)/(127n + 55). **S_0 is 12a_763.** The next failing member, S_2, has 16 crossings.

- **3 changes undo 3_1 # S_n for every whole number n**, and 3_1 # S(X) for every tangle X with D(X) trivial. `family.py` and `ball.py` accept the [certificate](../results/certificates/family_3_1_12a763.json), and we checked the
  members from n = -6 to 6 one by one. The diagrams have 21, 21 and 11 crossings.
- **S_n needs 3 changes, so the sum fails, for n = 0, n = 2 and every n >= 4, even or odd.** For n = 0 that is published ([2608.25256](https://arxiv.org/abs/2608.25256)). Owens' obstruction covers 2, 4, 5 and 6 (computed up to 12), and
  `python -m knotknower.plumbing 224 97`, also with `--odd`, covers every n >= 7. The chain after n - 1 twos is 4,2,2,6,2,2,3.
- **Undecided:** S_1 = 15a_47414 and S_3. For n < 0 the signature has size 2, and we know of no reason for 3 changes.
- **Signs:** the signatures of the trefoil and of S_n, n >= 0, are 2 and 4 in size with opposite signs. So the sum needs 2 or 3 changes.
- As for R_m, any nontrivial positive braid knot can take the place of the trefoil, up to mirror image.
