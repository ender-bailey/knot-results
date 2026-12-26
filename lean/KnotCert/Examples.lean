import KnotCert.Tangles

/-!
# A tangle that is not a row of crossings

Two crossings on top of three make a tangle `cross` of five crossings. `PT cross` is the table knot 14a_4513 and
`QT cross` is 15a_6341, up to mirror image. They are not two-bridge knots, so they are none of the knots `P n` and
`Q n`. The names come from SnapPy; Lean knows only the diagrams. 5_1 fails to add with both, and nothing is assumed.
-/

namespace KnotCert

/-! ## Checks for one tangle -/

def tangleOk (X : Diagram) : Bool :=
  (List.range 4).all (fun e => (labels X).count e == 1) && (labels X).all fun x => x < 4 || (labels X).count x == 2

theorem isTangle_of {X : Diagram} (h : tangleOk X = true) : IsTangle X := by
  simp only [tangleOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.or_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1, fun x hx h4 => (h.2 x hx).resolve_left (by omega)⟩

def leadsOk (d : Diagram) (s t : Nat) : Bool :=
  s < 4 * d.length && t < 4 * d.length && edge d (round s 2) == edge d t && round s 2 != t

def walkOk (d : Diagram) : Nat → List Nat → Nat → Bool
  | s, [], t => leadsOk d s t
  | s, r :: rs, t => leadsOk d s r && walkOk d r rs t

theorem leads_of {d : Diagram} {s t : Nat} (h : leadsOk d s t = true) : Leads 2 d s t := by
  simp only [leadsOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem walk_of {d : Diagram} : ∀ {W : List Nat} {s t : Nat}, walkOk d s W t = true → Walk (Leads 2 d) s W t
  | [], _, _, h => leads_of h
  | _ :: _, _, _, h => by
    simp only [walkOk, Bool.and_eq_true] at h
    exact ⟨leads_of h.1, walk_of h.2⟩

def knotOk (d : Diagram) (L : Layout) : Bool :=
  quick d L && tick (L.walk ++ L.walk.map (round · 2)) 0 == some (2 ^ (4 * d.length) - 1) &&
    match L.walk with
    | [] => false
    | s :: W => walkOk d s W s

theorem isKnot_of {d : Diagram} (L : Layout) (h : knotOk d L = true) : IsKnot d := by
  simp only [knotOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨L.bits, good_of_quick h1, L.walk, ?_, tick_range h2⟩
  split at h3
  · cases h3
  · rename_i e; rw [e]; exact walk_of h3

/-! ## The example -/

def cross : Diagram := [(4, 5, 6, 1), (5, 7, 3, 6), (8, 9, 4, 0), (10, 11, 9, 8), (2, 7, 11, 10)]

theorem cross_tangle : IsTangle cross := isTangle_of (by decide +kernel)
theorem cross_tie : IsKnot (tie cross) := isKnot_of (findLayout (tie cross)) (by decide +kernel)
theorem cross_P : IsKnot (PT cross) := isKnot_of (findLayout (PT cross)) (by decide +kernel)
theorem cross_Q : IsKnot (QT cross) := isKnot_of (findLayout (QT cross)) (by decide +kernel)

/-- With its ends joined, the tangle comes undone without any change. -/
theorem cross_free : Unknots (tie cross) 0 :=
  undoes_sound (c := [.move (.r2 0 3 2 2), .move (.r2 0 1 2 0), .move (.r1 0 1)])
    (by decide +kernel) (by decide +kernel) (.round 0)

theorem needs_P_cross {n : Nat} (h : Unknots (PT cross) n) : 2 ≤ n :=
  needs_of_bounds (L := ⟨[(true, true, true), (true, true, true), (true, false, false), (true, true, false), (true, false, true), (true, true, false), (true, false, true), (true, true, true), (true, true, true), (true, false, false), (false, false, true), (false, false, true), (true, false, false), (true, false, false), (true, false, false)], [0, 46, 41, 33, 28, 11, 4, 1, 10, 15, 18, 23, 26, 29, 38, 51, 54, 59, 45, 42, 50, 55, 58, 39, 32, 25, 20, 17, 12, 5], [[0, 6], [7, 9, 3], [1, 46, 42, 33, 25, 21, 17, 13, 5], [2, 10, 30, 38, 56, 45], [4, 14, 8], [15, 19, 23, 27, 29, 11], [12, 18], [16, 22], [20, 26], [24, 34, 28], [35, 37, 31], [32, 43, 50, 36], [51, 55, 59, 39], [40, 44, 57, 53, 49], [41, 47], [48, 54], [52, 58]]⟩)
    (e := 1) (vs := [[0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 2, 2, 0, 2, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 2, 2, 0, 2, 5, 5, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 2, 2, 0, 2, 5, 5, 8, 8, 11, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 2, 2, 0, 2, 5, 5, 8, 8, 11, 11, 14, 14, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 31, 31, 30, 30, 29, 29, 31, 29, 26, 26, 23, 23, 20, 20, 17, 17, 31, 17, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0], [0, 65, 65, 67, 67, 69, 69, 65, 69, 75, 75, 81, 81, 87, 87, 93, 93, 65, 93, 127, 127, 65, 127, 0, 0, 0, 0, 127, 96, 96, 65, 0, 0, 0, 0], [0, 65, 65, 67, 67, 69, 69, 65, 69, 75, 75, 81, 81, 87, 87, 93, 93, 65, 93, 127, 127, 65, 127, 0, 0, 0, 0, 127, 96, 96, 65, 192, 192, 0, 0]])
    (ks := [(27, 29), (28, 2)]) (paths := [[27, 29], [28, 2]])
    (by decide +kernel) (by decide +kernel) h

theorem needs_Q_cross {n : Nat} (h : Unknots (QT cross) n) : 2 ≤ n :=
  needs_of_bounds (L := ⟨[(true, true, true), (true, true, true), (true, false, false), (true, false, true), (true, true, false), (true, true, true), (true, true, true), (true, true, true), (true, false, false), (true, false, true), (true, true, false), (true, false, true), (true, false, true), (false, false, false), (false, false, false), (false, false, false)], [0, 11, 14, 19, 20, 35, 38, 43, 55, 58, 63, 49, 46, 54, 59, 62, 40, 37, 28, 25, 16, 13, 4, 1, 50, 45, 34, 29, 24, 21, 10, 5], [[0, 6], [7, 15, 19, 27, 31, 39, 43, 60, 49, 3], [1, 11, 5], [2, 50, 46, 34, 22, 10], [4, 8, 14], [9, 23, 17, 13], [12, 18], [16, 20, 26], [21, 35, 29, 25], [24, 30], [28, 32, 38], [33, 47, 54, 41, 37], [36, 42], [40, 55, 59, 63], [44, 48, 61, 57, 53], [45, 51], [52, 58], [56, 62]]⟩)
    (e := 1) (vs := [[0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 1, 1, 6, 6, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 3, 3, 7, 7, 11, 11, 11, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0], [0, 3, 3, 7, 7, 11, 11, 11, 3, 23, 23, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0], [0, 11, 11, 14, 14, 17, 17, 17, 11, 26, 26, 35, 35, 35, 11, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0], [0, 11, 11, 14, 14, 17, 17, 17, 11, 26, 26, 35, 35, 35, 11, 68, 68, 0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0, 0], [0, 41, 41, 43, 43, 45, 45, 45, 41, 51, 51, 57, 57, 57, 41, 79, 79, 101, 101, 101, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0], [0, 41, 41, 43, 43, 45, 45, 45, 41, 51, 51, 57, 57, 57, 41, 79, 79, 101, 101, 101, 41, 183, 183, 0, 0, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 0, 0]])
    (ks := [(33, 29)]) (paths := [[33, 29], [35, 33, 29, 34], [23, 24, 33, 29, 34, 36]])
    (by decide +kernel) (by decide +kernel) h

/-- 5_1 fails to add with 14a_4513 and with 15a_6341: each sum can be undone in 3 changes. -/
theorem P_cross_fails : Fails Lower.k5_1 (PT cross) (connectedSum Lower.k5_1 (PT cross)) :=
  P_tangle_fails cross_tangle cross_P cross_tie cross_free fun _ => needs_P_cross

theorem Q_cross_fails : Fails Lower.k5_1 (QT cross) (connectedSum Lower.k5_1 (QT cross)) :=
  Q_tangle_fails cross_tangle cross_Q cross_tie cross_free fun _ => needs_Q_cross

end KnotCert
