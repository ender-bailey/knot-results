import KnotCert.Families
import KnotCert.Examples
import KnotCert.Arms
import KnotCert.Spots
import KnotCert.Pile
import KnotCert.Three
import KnotCert.Sum_3_1_12a_763
import KnotCert.Sum_4_1_9_10
import KnotCert.Sum_5_1_10_41
import KnotCert.Sum_5_1_11a_140
import KnotCert.Sum_5_1_11a_174
import KnotCert.Sum_5_1_12a_378
import KnotCert.Sum_5_1_12a_528
import KnotCert.Sum_5_1_12a_541
import KnotCert.Sum_5_1_13a_2116
import KnotCert.Sum_5_1_14a_10540
import KnotCert.Sum_5_1_8_2
import KnotCert.Sum_5_1_9_20
import KnotCert.Sum_5_1_9_8
import KnotCert.Sum_7_1_7_1
import KnotCert.Sum_7_7_9_13
import KnotCert.Sum_8_13_9_13
import KnotCert.Table

/-!
# Additivity fails

For mirror 7_1 # 7_1, mirror 5_1 # 8_2 and 5_1 with mirror 9_20,
mirror 11a_140, mirror 12a_541 and 13a_2116 both halves are proved here, and
`all_fail` in `Table.lean` does the same for 28 more pairs. `Families.lean` proves that 5_1 fails to
add with every member of two infinite families. The hypotheses for
4_1 # mirror 9_10, 7_7 # 9_13 and 8_13 # 9_13 are literature results: 9_10 and 9_13 need 3 changes by
Owens (arXiv:math/0506485), using four-dimensional topology. The one for mirror 3_1 # 12a_763 is from Gebel and
Prangley (arXiv:2608.25256).
-/

namespace KnotCert

/-- mirror 7_1 # 7_1 can be undone in 5 changes, and the summands need 3 each. -/
theorem fails_7_1_7_1 :
    Fails (mirror Sum_7_1_7_1.k7_1) Sum_7_1_7_1.k7_1 Sum_7_1_7_1.sum :=
  ⟨5, Sum_7_1_7_1.unknots, fun a b ha hb => by
    have := Lower.needs_mirror_7_1 ha; have := Lower.needs_7_1 hb; omega⟩

/-- mirror 5_1 # 8_2 can be undone in 3 changes, and the summands need 2 each. -/
theorem fails_5_1_8_2 :
    Fails (mirror Sum_5_1_8_2.k5_1) Sum_5_1_8_2.k8_2 Sum_5_1_8_2.sum :=
  ⟨3, Sum_5_1_8_2.unknots, fun a b ha hb => by
    have := Lower.needs_mirror_5_1 ha; have := Lower.needs_8_2 hb; omega⟩

/-- 5_1 # mirror 9_20 can be undone in 3 changes, and the summands need 2 each. -/
theorem fails_5_1_9_20 :
    Fails Sum_5_1_9_20.k5_1 (mirror Sum_5_1_9_20.k9_20) Sum_5_1_9_20.sum :=
  ⟨3, Sum_5_1_9_20.unknots, fun a b ha hb => by
    have := Lower.needs_5_1 ha; have := Lower.needs_mirror_9_20 hb; omega⟩

/-- 5_1 # mirror 9_8 can be undone in 3 changes, and 5_1 needs 2. That 9_8 needs 2 is a
literature result: the signature shows only that it needs 1. -/
theorem fails_5_1_9_8
    (h : ∀ n, Unknots (mirror Sum_5_1_9_8.k9_8) n → 2 ≤ n) :
    Fails Sum_5_1_9_8.k5_1 (mirror Sum_5_1_9_8.k9_8) Sum_5_1_9_8.sum :=
  ⟨3, Sum_5_1_9_8.unknots, fun a b ha hb => by
    have := Lower.needs_5_1 ha; have := h b hb; omega⟩

/-- 4_1 # mirror 9_10 can be undone in 3 changes, and 4_1 needs 1. That 9_10 needs 3 is
assumed. -/
theorem fails_4_1_9_10
    (h : ∀ n, Unknots (mirror Sum_4_1_9_10.k9_10) n → 3 ≤ n) :
    Fails Sum_4_1_9_10.k4_1 (mirror Sum_4_1_9_10.k9_10) Sum_4_1_9_10.sum :=
  ⟨3, Sum_4_1_9_10.unknots, fun a b ha hb => by
    have := Lower.needs_4_1 ha; have := h b hb; omega⟩

/-- mirror 3_1 # 12a_763 can be undone in 3 changes, and 3_1 needs 1. That 12a_763 needs 3 is
assumed: the signature shows only that it needs 2 (`Lower.needs_12a_763`). -/
theorem fails_3_1_12a_763
    (h : ∀ n, Unknots Sum_3_1_12a_763.k12a_763 n → 3 ≤ n) :
    Fails (mirror Sum_3_1_12a_763.k3_1) Sum_3_1_12a_763.k12a_763 Sum_3_1_12a_763.sum :=
  ⟨3, Sum_3_1_12a_763.unknots, fun a b ha hb => by
    have := Lower.needs_mirror_3_1 ha; have := h b hb; omega⟩

/-- 7_7 # 9_13 can be undone in 3 changes, and 7_7 needs 1. That 9_13 needs 3 is
assumed: the signature shows only that it needs 2 (`Lower.needs_9_13`). -/
theorem fails_7_7_9_13
    (h : ∀ n, Unknots Sum_7_7_9_13.k9_13 n → 3 ≤ n) :
    Fails Sum_7_7_9_13.k7_7 Sum_7_7_9_13.k9_13 Sum_7_7_9_13.sum :=
  ⟨3, Sum_7_7_9_13.unknots, fun a b ha hb => by
    have := Lower.needs_7_7 ha; have := h b hb; omega⟩

/-- 8_13 # 9_13 can be undone in 3 changes, and 8_13 needs 1. That 9_13 needs 3 is
assumed, as for 7_7 # 9_13. -/
theorem fails_8_13_9_13
    (h : ∀ n, Unknots Sum_8_13_9_13.k9_13 n → 3 ≤ n) :
    Fails Sum_8_13_9_13.k8_13 Sum_8_13_9_13.k9_13 Sum_8_13_9_13.sum :=
  ⟨3, Sum_8_13_9_13.unknots, fun a b ha hb => by
    have := Lower.needs_8_13 ha; have := h b hb; omega⟩

/-- 5_1 # mirror 11a_140 can be undone in 3 changes, and the summands need 2 each. -/
theorem fails_5_1_11a_140 :
    Fails Sum_5_1_11a_140.k5_1 (mirror Sum_5_1_11a_140.k11a_140) Sum_5_1_11a_140.sum :=
  ⟨3, Sum_5_1_11a_140.unknots, fun a b ha hb => by
    have := Lower.needs_5_1 ha; have := Lower.needs_mirror_11a_140 hb; omega⟩

/-- 5_1 # mirror 10_41 can be undone in 3 changes, and 5_1 needs 2. That 10_41 needs 2 is
assumed: the signature shows only that it needs 1 (`Lower.needs_mirror_10_41`). -/
theorem fails_5_1_10_41
    (h : ∀ n, Unknots (mirror Sum_5_1_10_41.k10_41) n → 2 ≤ n) :
    Fails Sum_5_1_10_41.k5_1 (mirror Sum_5_1_10_41.k10_41) Sum_5_1_10_41.sum :=
  ⟨3, Sum_5_1_10_41.unknots, fun a b ha hb => by
    have := Lower.needs_5_1 ha; have := h b hb; omega⟩

/-- 5_1 # mirror 12a_541 can be undone in 3 changes, and the summands need 2 each. -/
theorem fails_5_1_12a_541 :
    Fails Sum_5_1_12a_541.k5_1 (mirror Sum_5_1_12a_541.k12a_541) Sum_5_1_12a_541.sum :=
  ⟨3, Sum_5_1_12a_541.unknots, fun a b ha hb => by
    have := Lower.needs_5_1 ha; have := Lower.needs_mirror_12a_541 hb; omega⟩

/-- 5_1 # 13a_2116 can be undone in 3 changes, and the summands need 2 each. -/
theorem fails_5_1_13a_2116 :
    Fails Sum_5_1_13a_2116.k5_1 Sum_5_1_13a_2116.k13a_2116 Sum_5_1_13a_2116.sum :=
  ⟨3, Sum_5_1_13a_2116.unknots, fun a b ha hb => by
    have := Lower.needs_5_1 ha; have := Lower.needs_13a_2116 hb; omega⟩

/-- 5_1 # mirror 12a_378 can be undone in 3 changes, and 5_1 needs 2. That 12a_378 needs 2 is
assumed: the signature shows only that it needs 1 (`Lower.needs_mirror_12a_378`). -/
theorem fails_5_1_12a_378
    (h : ∀ n, Unknots (mirror Sum_5_1_12a_378.k12a_378) n → 2 ≤ n) :
    Fails Sum_5_1_12a_378.k5_1 (mirror Sum_5_1_12a_378.k12a_378) Sum_5_1_12a_378.sum :=
  ⟨3, Sum_5_1_12a_378.unknots, fun a b ha hb => by
    have := Lower.needs_5_1 ha; have := h b hb; omega⟩

/-- 5_1 # 11a_174 can be undone in 3 changes, and 5_1 needs 2. That 11a_174 needs 2 is
assumed: the signature shows only that it needs 1 (`Lower.needs_11a_174`). -/
theorem fails_5_1_11a_174
    (h : ∀ n, Unknots Sum_5_1_11a_174.k11a_174 n → 2 ≤ n) :
    Fails Sum_5_1_11a_174.k5_1 Sum_5_1_11a_174.k11a_174 Sum_5_1_11a_174.sum :=
  ⟨3, Sum_5_1_11a_174.unknots, fun a b ha hb => by
    have := Lower.needs_5_1 ha; have := h b hb; omega⟩

/-- 5_1 # 12a_528 can be undone in 3 changes, and 5_1 needs 2. That 12a_528 needs 2 is
assumed: the signature shows only that it needs 1 (`Lower.needs_12a_528`). -/
theorem fails_5_1_12a_528
    (h : ∀ n, Unknots Sum_5_1_12a_528.k12a_528 n → 2 ≤ n) :
    Fails Sum_5_1_12a_528.k5_1 Sum_5_1_12a_528.k12a_528 Sum_5_1_12a_528.sum :=
  ⟨3, Sum_5_1_12a_528.unknots, fun a b ha hb => by
    have := Lower.needs_5_1 ha; have := h b hb; omega⟩

/-- 5_1 # 14a_10540 can be undone in 3 changes, and 5_1 needs 2. That 14a_10540 needs 2 is
assumed: the signature shows only that it needs 1 (`Lower.needs_14a_10540`). -/
theorem fails_5_1_14a_10540
    (h : ∀ n, Unknots Sum_5_1_14a_10540.k14a_10540 n → 2 ≤ n) :
    Fails Sum_5_1_14a_10540.k5_1 Sum_5_1_14a_10540.k14a_10540 Sum_5_1_14a_10540.sum :=
  ⟨3, Sum_5_1_14a_10540.unknots, fun a b ha hb => by
    have := Lower.needs_5_1 ha; have := h b hb; omega⟩

#print axioms signature_bound
#print axioms fails_7_1_7_1
#print axioms fails_5_1_8_2
#print axioms fails_5_1_9_20
#print axioms fails_5_1_9_8
#print axioms all_fail
#print axioms fails_3_1_12a_763
#print axioms fails_7_7_9_13
#print axioms fails_8_13_9_13
#print axioms fails_5_1_11a_140
#print axioms fails_5_1_10_41
#print axioms fails_5_1_12a_541
#print axioms fails_5_1_13a_2116
#print axioms fails_5_1_12a_378
#print axioms fails_5_1_11a_174
#print axioms fails_5_1_12a_528
#print axioms fails_5_1_14a_10540
#print axioms fails_4_1_9_10
#print axioms P_fails
#print axioms Q_fails
#print axioms P_fails_all
#print axioms Q_fails_all
#print axioms P_tangle
#print axioms Q_tangle
#print axioms P_cross_fails
#print axioms Q_cross_fails
#print axioms P_beside
#print axioms Q_beside
#print axioms P_cross_family
#print axioms Q_cross_family
#print axioms P_cross'_family
#print axioms Q_cross'_family
#print axioms T_tangle
#print axioms F_tangle
#print axioms T_family
#print axioms F_family
#print axioms T_cross
#print axioms F_cross
#print axioms T_tangle_fails
#print axioms F_tangle_fails
#print axioms T_family_fails
#print axioms F_family_fails
#print axioms L_tangle
#print axioms L_family
#print axioms L_cross
#print axioms L_tangle_fails
#print axioms L_family_fails
#print axioms S_tangle
#print axioms S_family
#print axioms S_tangle_fails
#print axioms S_family_fails
#print axioms side_slope
#print axioms P_pile
#print axioms Q_pile
#print axioms T_pile
#print axioms F_pile
#print axioms L_pile
#print axioms S_pile
#print axioms L_even
#print axioms K_even
#print axioms R_all

end KnotCert
