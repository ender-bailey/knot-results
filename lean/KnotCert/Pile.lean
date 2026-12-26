import KnotCert.Side
import KnotCert.Spots

/-!
# Rows of pieces

Six pieces: a crossing of either type (slope -1 and 1), `cross` and `cross'` (slope -6 and -12), and their mirror images
(slope 6 and 12). `pile p ps` puts any number of them side by side, in any order.

* `P_pile`, `Q_pile`: 5_1 fails to add with P around the row if the slopes of its pieces add up to -1 or less, and with Q
  around the row if they add up to 0 or less. Nothing is assumed.
* `T_pile`, `F_pile`, `L_pile`, `S_pile`: three changes undo the sums of 3_1 and 4_1 with their partners around any row of pieces.

With at least two of the bigger pieces, the knot is not a Montesinos knot of the kind in `Arms.lean`: the double cover of
such a row is the outside of a sum of torus knots. That is classical and not proved here.
-/

namespace KnotCert

/-- A tangle that can stand in a row. -/
structure Piece where
  diagram : Diagram
  slope : Int
  /-- The moves that undo it at the end of a row, and the edge that is left. -/
  steps : List Short
  last : Nat

structure Piece.Fine (p : Piece) : Prop where
  tangle : IsTangle p.diagram
  tied : IsKnot (tie p.diagram)
  free : Unknots (tie p.diagram) 0
  slopes : Slope p.diagram p.slope
  ending : endingOk p.diagram p.steps p.last = true

/-- The pieces side by side. The first one is on the left. -/
def pile (p : Piece) : List Piece → Diagram
  | [] => p.diagram
  | q :: ps => side (pile p ps) q.diagram

/-- The slopes of all pieces together. -/
def height (ps : List Piece) : Int := (ps.map (·.slope)).sum

theorem Seed.side {T : Temp} {M : Nat} {p : Piece} (hp : p.Fine) (hT : T.takes M p.diagram = true) {X : Diagram} {N : Rat}
    (h : Seed T M X N) : Seed T M (side X p.diagram) (N + p.slope) :=
  have ht := side_tie hp.ending h.tangle h.tied
  ⟨side_tangle h.tangle hp.tangle, side_knot hT h.tangle h.knot, ht.1, ht.2 h.free, side_slope h.slope hp.slopes⟩

/-- A row of pieces inherits everything from its pieces. -/
theorem pile_seed {T : Temp} {M : Nat} {p : Piece} (hp : p.Fine) (hK : IsKnot (T.plug M p.diagram)) :
    ∀ {ps : List Piece}, (∀ q ∈ ps, q.Fine ∧ T.takes M q.diagram = true) → Seed T M (pile p ps) (height (p :: ps) : Int)
  | [], _ => by
    rw [show height [p] = p.slope by simp [height]]
    exact ⟨hp.tangle, hK, hp.tied, hp.free, hp.slopes⟩
  | q :: ps, h => by
    have ih := pile_seed hp hK (ps := ps) fun r hr => h r (List.mem_cons_of_mem _ hr)
    have := ih.side (h q (by simp)).1 (h q (by simp)).2
    rwa [← Rat.intCast_add, show height (p :: ps) + q.slope = height (p :: q :: ps) by simp [height]; omega] at this

/-! ## The six pieces -/

def less : Piece := ⟨rung, -1, [.move (.r1 0 1)], 8⟩
def more : Piece := ⟨mirror rung, 1, [.move (.r1 0 0)], 8⟩
def arms23 : Piece := ⟨cross, -6, [.move (.r2 1 1 4 0), .move (.r2 2 0 0 1), .move (.r1 0 1)], 7⟩
def arms23' : Piece := ⟨mirror cross, 6, [.move (.r2 4 3 1 0), .move (.r2 2 3 0 0), .move (.r1 0 0)], 7⟩
def three : Piece := ⟨cross', -12, [.move (.r2 2 1 6 0), .move (.r2 4 0 1 1), .move (.r2 2 0 0 1), .move (.r1 0 1)], 7⟩
def three' : Piece := ⟨mirror cross', 12, [.move (.r2 2 0 6 3), .move (.r2 4 3 1 0), .move (.r2 2 3 0 0), .move (.r1 0 0)], 7⟩

def pieces : List Piece := [less, more, arms23, arms23', three, three']

theorem less_fine : less.Fine := ⟨rung_tangle, rung_tie, rung_free, rung_slope, by decide +kernel⟩

theorem more_fine : more.Fine :=
  ⟨isTangle_of (by decide +kernel), isKnot_of (findLayout (tie more.diagram)) (by decide +kernel),
    undoes_sound (c := [.move (.r1 0 2)]) (by decide +kernel) (by decide +kernel) (.round 0),
    slope_of_check (bits := [(false, true, true)]) (v := [1, 0, 1, 0]) (ds := [(-1, 0, 1), (1, 0, 2)]) (low := [0, 2])
      (high := [1, 3]) (by decide +kernel), by decide +kernel⟩

theorem arms23_fine : arms23.Fine := ⟨cross_tangle, cross_tie, cross_free, cross_slope, by decide +kernel⟩

theorem arms23'_fine : arms23'.Fine :=
  ⟨isTangle_of (by decide +kernel), isKnot_of (findLayout (tie arms23'.diagram)) (by decide +kernel),
    undoes_sound (c := [.move (.r2 0 2 2 1), .move (.r2 0 0 2 3), .move (.r1 0 0)]) (by decide +kernel) (by decide +kernel)
      (.round 0),
    slope_of_check
      (bits := [(false, true, true), (false, true, true), (true, true, true), (true, true, true), (true, true, true)])
      (v := [1, 0, 1, 0, 3, 3, 0, 3, 1, 3, 1, 3])
      (ds := [(3, 6, 1), (2, 8, 10), (-6, 0, 1), (4, 0, 8), (2, 11, 9), (1, 5, 7), (4, 9, 4), (4, 4, 5)])
      (low := [0, 8, 10, 2]) (high := [1, 6, 3]) (by decide +kernel), by decide +kernel⟩

theorem three_fine : three.Fine := ⟨cross'_tangle, cross'_tie, cross'_free, cross'_slope, by decide +kernel⟩

theorem three'_fine : three'.Fine :=
  ⟨isTangle_of (by decide +kernel), isKnot_of (findLayout (tie three'.diagram)) (by decide +kernel),
    undoes_sound (c := [.move (.r2 0 2 3 1), .move (.r2 0 2 2 1), .move (.r2 0 0 2 3), .move (.r1 0 0)]) (by decide +kernel)
      (by decide +kernel) (.round 0),
    slope_of_check
      (bits := [(false, true, true), (false, true, true), (false, true, true), (true, true, true), (true, true, true),
        (true, true, true), (true, true, true)])
      (v := [1, 0, 1, 0, 4, 4, 0, 4, 0, 4, 1, 4, 1, 4, 1, 4])
      (ds := [(4, 8, 6), (3, 12, 14), (8, 6, 1), (6, 10, 12), (-12, 0, 1), (9, 0, 10), (3, 15, 13), (1, 7, 9), (6, 13, 11),
        (5, 5, 7), (9, 11, 4), (9, 4, 5)])
      (low := [0, 10, 12, 14, 2]) (high := [1, 6, 8, 3]) (by decide +kernel), by decide +kernel⟩

theorem pieces_fine {p : Piece} (h : p ∈ pieces) : p.Fine := by
  simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact less_fine
  · exact more_fine
  · exact arms23_fine
  · exact arms23'_fine
  · exact three_fine
  · exact three'_fine

/-- Whether a template takes all six pieces. -/
def Temp.welcomes (T : Temp) (M : Nat) : Bool :=
  pieces.all fun p => T.takes M p.diagram && knotOk (T.plug M p.diagram) (findLayout (T.plug M p.diagram))

theorem pieces_seed {T : Temp} {M : Nat} (hT : T.welcomes M = true) {p : Piece} {ps : List Piece}
    (h : ∀ q ∈ p :: ps, q ∈ pieces) : Seed T M (pile p ps) (height (p :: ps) : Int) := by
  have hT : ∀ q ∈ pieces, T.takes M q.diagram = true ∧ IsKnot (T.plug M q.diagram) := fun q hq => by
    have := List.all_eq_true.mp hT q hq
    simp only [Bool.and_eq_true] at this
    exact ⟨this.1, isKnot_of _ this.2⟩
  exact pile_seed (pieces_fine (h p (by simp))) (hT p (h p (by simp))).2 fun q hq =>
    have := h q (List.mem_cons_of_mem _ hq); ⟨pieces_fine this, (hT q this).1⟩

/-! ## Partners of 5_1, 3_1 and 4_1 -/

/-- 5_1 fails to add with P around any row of the six pieces with slopes that add up to -1 or less. -/
theorem P_pile {p : Piece} {ps : List Piece} (h : ∀ q ∈ p :: ps, q ∈ pieces) (hN : height (p :: ps) ≤ -1) :
    Fails Lower.k5_1 (PT (pile p ps)) (connectedSum Lower.k5_1 (PT (pile p ps))) :=
  have s := pieces_seed (T := gap [-1, -1, -1, -4, -1, -2]) (M := 23) (by decide +kernel) h
  P_rule s.tangle s.knot s.tied s.free s.slope (by have := Rat.intCast_le_intCast.mpr hN; exact this)

/-- 5_1 fails to add with Q around any row of the six pieces with slopes that add up to 0 or less. -/
theorem Q_pile {p : Piece} {ps : List Piece} (h : ∀ q ∈ p :: ps, q ∈ pieces) (hN : height (p :: ps) ≤ 0) :
    Fails Lower.k5_1 (QT (pile p ps)) (connectedSum Lower.k5_1 (QT (pile p ps))) :=
  have s := pieces_seed (T := gap [2, 1, 2, 1, 2, 1, 2]) (M := 25) (by decide +kernel) h
  Q_rule s.tangle s.knot s.tied s.free s.slope (by have := Rat.intCast_le_intCast.mpr hN; exact this)

/-- Three changes undo the sum of the trefoil with its partner around any row of the six pieces. -/
theorem T_pile {p : Piece} {ps : List Piece} (h : ∀ q ∈ p :: ps, q ∈ pieces) :
    Unknots (connectedSum (mirror Lower.k3_1) (RT (pile p ps))) 3 :=
  have s := pieces_seed (T := TangleT.outside) (M := 27) (by decide +kernel) h
  T_tangle s.tangle s.knot s.tied s.free

/-- The same for 4_1. -/
theorem F_pile {p : Piece} {ps : List Piece} (h : ∀ q ∈ p :: ps, q ∈ pieces) :
    Unknots (connectedSum Lower.k4_1 (KT (pile p ps))) 3 :=
  have s := pieces_seed (T := TangleF.outside) (M := 25) (by decide +kernel) h
  F_tangle s.tangle s.knot s.tied s.free

/-- The same for the second partner of 4_1. -/
theorem L_pile {p : Piece} {ps : List Piece} (h : ∀ q ∈ p :: ps, q ∈ pieces) :
    Unknots (connectedSum Lower.k4_1 (LT (pile p ps))) 3 :=
  have s := pieces_seed (T := TangleL.outside) (M := 25) (by decide +kernel) h
  L_tangle s.tangle s.knot s.tied s.free

/-- The same for the third partner of 4_1. -/
theorem S_pile {p : Piece} {ps : List Piece} (h : ∀ q ∈ p :: ps, q ∈ pieces) :
    Unknots (connectedSum Lower.k4_1 (ST (pile p ps))) 3 :=
  have s := pieces_seed (T := TangleS.outside) (M := 27) (by decide +kernel) h
  S_tangle s.tangle s.knot s.tied s.free

end KnotCert
