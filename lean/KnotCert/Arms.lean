import KnotCert.Slopes

/-!
# Four infinite families of partners of 5_1 that are not two-bridge knots

The tangle `cross` has two crossings on top of three, and `cross'` has three on top of four. Put a row of any number of
crossings beside one of them, and the result into the free spot of P or Q. The knots are Montesinos knots with three arms. The
arms are 1/2 and 1/3, or 1/3 and 1/4, with opposite signs, beside the arm that holds the row.

The slopes are -6 and -12, so 5_1 fails to add for every `n ≤ 5` or `n ≤ 11` with P, and for every `n ≤ 6` or `n ≤ 12` with
Q. Nothing is assumed. SnapPy names the smallest ones, up to mirror image: 14a_4513 (`cross`, P, `n = 0`), 14a_1694 (P, `n = 1`),
15a_6341 (Q, `n = 0`) and 15a_25968 (Q, `n = 1`). That the knots are not two-bridge, and that they are all different, is
classical and not proved here.
-/

namespace KnotCert

theorem cross_slope : Slope cross ((-6 : Int) : Rat) :=
  slope_of_check
    (bits := [(true, true, true), (true, true, true), (false, true, true), (false, true, true), (false, true, true)])
    (v := [1, 0, 1, 0, 3, 3, 0, 3, 1, 3, 1, 3])
    (ds := [(-3, 3, 6), (-2, 10, 2), (-6, 6, 1), (-4, 8, 10), (6, 0, 1), (-6, 0, 8), (-2, 11, 9), (-4, 9, 4), (-3, 4, 5)])
    (low := [0, 8, 10, 2]) (high := [1, 6, 3]) (by decide +kernel)

/-- 5_1 fails to add with P around `cross` and `n` twists, for every whole number `n ≤ 5`. -/
theorem P_cross_family {n : Int} (hn : n ≤ 5) :
    Fails Lower.k5_1 (PT (beside cross n)) (connectedSum Lower.k5_1 (PT (beside cross n))) :=
  P_beside cross_tangle cross_P cross_tie cross_free cross_slope (by omega)

/-- 5_1 fails to add with Q around `cross` and `n` twists, for every whole number `n ≤ 6`. -/
theorem Q_cross_family {n : Int} (hn : n ≤ 6) :
    Fails Lower.k5_1 (QT (beside cross n)) (connectedSum Lower.k5_1 (QT (beside cross n))) :=
  Q_beside cross_tangle cross_Q cross_tie cross_free cross_slope (by omega)

/-! ## Three crossings on top of four -/

def cross' : Diagram := [(4, 5, 6, 1), (5, 7, 8, 6), (7, 9, 3, 8), (10, 11, 4, 0), (12, 13, 11, 10), (14, 15, 13, 12), (2, 9, 15, 14)]

theorem cross'_tangle : IsTangle cross' := isTangle_of (by decide +kernel)
theorem cross'_tie : IsKnot (tie cross') := isKnot_of (findLayout (tie cross')) (by decide +kernel)
theorem cross'_P : IsKnot (PT cross') := isKnot_of (findLayout (PT cross')) (by decide +kernel)
theorem cross'_Q : IsKnot (QT cross') := isKnot_of (findLayout (QT cross')) (by decide +kernel)

theorem cross'_free : Unknots (tie cross') 0 :=
  undoes_sound (c := [.move (.r2 0 3 3 2), .move (.r2 0 3 2 2), .move (.r2 0 1 2 0), .move (.r1 0 1)])
    (by decide +kernel) (by decide +kernel) (.round 0)

theorem cross'_slope : Slope cross' ((-12 : Int) : Rat) :=
  slope_of_check
    (bits := [(true, true, true), (true, true, true), (true, true, true), (false, true, true), (false, true, true),
      (false, true, true), (false, true, true)])
    (v := [1, 0, 1, 0, 4, 4, 0, 4, 0, 4, 1, 4, 1, 4, 1, 4])
    (ds := [(-4, 3, 8), (-3, 14, 2), (-8, 8, 6), (-6, 12, 14), (-12, 6, 1), (-9, 10, 12), (12, 0, 1), (-12, 0, 10),
      (-3, 15, 13), (-6, 13, 11), (-4, 5, 7), (-9, 11, 4), (-8, 4, 5)])
    (low := [0, 10, 12, 14, 2]) (high := [1, 6, 8, 3]) (by decide +kernel)

/-- 5_1 fails to add with P around `cross'` and `n` twists, for every whole number `n ≤ 11`. -/
theorem P_cross'_family {n : Int} (hn : n ≤ 11) :
    Fails Lower.k5_1 (PT (beside cross' n)) (connectedSum Lower.k5_1 (PT (beside cross' n))) :=
  P_beside cross'_tangle cross'_P cross'_tie cross'_free cross'_slope (by omega)

/-- 5_1 fails to add with Q around `cross'` and `n` twists, for every whole number `n ≤ 12`. -/
theorem Q_cross'_family {n : Int} (hn : n ≤ 12) :
    Fails Lower.k5_1 (QT (beside cross' n)) (connectedSum Lower.k5_1 (QT (beside cross' n))) :=
  Q_beside cross'_tangle cross'_Q cross'_tie cross'_free cross'_slope (by omega)

end KnotCert
