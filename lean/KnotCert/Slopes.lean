import KnotCert.Twist
import KnotCert.Examples

/-!
# Infinite families from any tangle

`P_rule` and `Q_rule`: if a tangle has slope at most -1 (for P) or 0 (for Q), and its ends joined give the round unknot,
then 5_1 fails to add with `PT X`, or `QT X`. `P_beside` and `Q_beside`: the same with any number of
twists beside the tangle, up to a bound on one side. So one tangle gives infinitely many partners of 5_1. Nothing is assumed.
-/

namespace KnotCert

/-! ## The outside of P and of Q -/

theorem P_steep : (gap [-1, -1, -1, -4, -1, -2]).steep 23 1
    [[0, 30, 31, 30, 31, 30, 31, 28, 28, 28, 31, 28, 31, 28, 31, 28, 31, 14, 14, 14, 31, 0, 0]]
    [(3, 2), (8, 1), (18, 7), (22, 17)]
    [[3, 2], [5, 3, 2, 4], [8, 1], [9, 8, 1, 3, 2, 4, 6], [11, 9, 8, 1, 3, 2, 4, 6, 10], [13, 11, 9, 8, 1, 3, 2, 4, 6, 10, 12], [15, 7, 8, 1, 3, 2, 4, 6, 10, 12, 14], [18, 7], [19, 18, 7, 8, 1, 3, 2, 4, 6, 10, 12, 14, 16], [22, 17]]
    [22, 21] [20, 16, 14, 12, 10, 6, 4, 2] 2 = true := by
  decide +kernel

theorem Q_steep : (gap [2, 1, 2, 1, 2, 1, 2]).steep 25 0
    [[0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 1, 4, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 3, 3, 5, 5, 7, 7, 7, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [0, 3, 3, 5, 5, 7, 7, 7, 3, 13, 13, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [0, 11, 11, 12, 12, 13, 13, 13, 11, 16, 16, 19, 19, 19, 11, 0, 0, 0, 0, 0, 11, 0, 0, 0, 0], [0, 11, 11, 12, 12, 13, 13, 13, 11, 16, 16, 19, 19, 19, 11, 30, 30, 0, 0, 0, 11, 0, 0, 0, 0], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0]]
    [] [] [24, 23] [20, 14, 8, 2, 1] 2 = true := by
  decide +kernel

theorem P_rule {X : Diagram} (hX : IsTangle X) (hP : IsKnot (PT X)) (hD : IsKnot (tie X)) (h : Unknots (tie X) 0)
    {N : Rat} (hS : Slope X N) (hN : N ≤ -1) : Fails Lower.k5_1 (PT X) (connectedSum Lower.k5_1 (PT X)) :=
  P_tangle_fails hX hP hD h fun _ hk => Temp.needs_slope P_steep hX hP hD h hS (by simpa using hN) hk

theorem Q_rule {X : Diagram} (hX : IsTangle X) (hQ : IsKnot (QT X)) (hD : IsKnot (tie X)) (h : Unknots (tie X) 0)
    {N : Rat} (hS : Slope X N) (hN : N ≤ 0) : Fails Lower.k5_1 (QT X) (connectedSum Lower.k5_1 (QT X)) :=
  Q_tangle_fails hX hQ hD h fun _ hk => Temp.needs_slope Q_steep hX hQ hD h hS (by simpa using hN) hk

/-- One tangle gives infinitely many partners: `n` twists beside it, for every whole number `n ≤ -1 - N`. -/
theorem P_beside {X : Diagram} (hX : IsTangle X) (hP : IsKnot (PT X)) (hD : IsKnot (tie X)) (h : Unknots (tie X) 0)
    {N : Int} (hS : Slope X N) {n : Int} (hn : N + n ≤ -1) :
    Fails Lower.k5_1 (PT (beside X n)) (connectedSum Lower.k5_1 (PT (beside X n))) :=
  have s := (Seed.mk (T := gap [-1, -1, -1, -4, -1, -2]) (M := 23) hX hP hD h hS).beside (by decide +kernel) n
  P_rule s.tangle s.knot s.tied s.free s.slope (by have := Rat.intCast_le_intCast.mpr hn; exact this)

theorem Q_beside {X : Diagram} (hX : IsTangle X) (hQ : IsKnot (QT X)) (hD : IsKnot (tie X)) (h : Unknots (tie X) 0)
    {N : Int} (hS : Slope X N) {n : Int} (hn : N + n ≤ 0) :
    Fails Lower.k5_1 (QT (beside X n)) (connectedSum Lower.k5_1 (QT (beside X n))) :=
  have s := (Seed.mk (T := gap [2, 1, 2, 1, 2, 1, 2]) (M := 25) hX hQ hD h hS).beside (by decide +kernel) n
  Q_rule s.tangle s.knot s.tied s.free s.slope (by have := Rat.intCast_le_intCast.mpr hn; exact this)

/-! ## Checking the slope of a given tangle -/

/-- The value of `c₁ y(i₁) + c₂ y(i₂) + ..`. -/
def weigh : List (Int × Nat) → Vec → Rat
  | [], _ => 0
  | (c, i) :: L, y => c * y i + weigh L y

def coef (i : Nat) : List (Int × Nat) → Int
  | [] => 0
  | (c, j) :: L => (if j = i then c else 0) + coef i L

theorem weigh_append (A B : List (Int × Nat)) (y : Vec) : weigh (A ++ B) y = weigh A y + weigh B y := by
  induction A with
  | nil => simp only [List.nil_append, weigh]; grind
  | cons p A ih => simp only [List.cons_append, weigh, ih]; grind

/-- Take one index out of a sum. -/
theorem weigh_drop (i : Nat) (y : Vec) : ∀ L : List (Int × Nat),
    weigh L y = coef i L * y i + weigh (L.filter (·.2 != i)) y
  | [] => by simp only [List.filter_nil, weigh, coef, Rat.intCast_zero]; grind
  | (c, j) :: L => by
    have ih := weigh_drop i y L
    by_cases h : j = i
    · subst h
      rw [List.filter_cons_of_neg (by simp)]
      simp only [weigh, coef, if_true, Rat.intCast_add, ih]; grind
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [weigh, coef, if_neg h, Rat.intCast_add, ih]; grind

theorem coef_filter {i j : Nat} (h : i ≠ j) : ∀ L : List (Int × Nat), coef i (L.filter (·.2 != j)) = coef i L
  | [] => rfl
  | (c, k) :: L => by
    by_cases hk : k = j
    · rw [List.filter_cons_of_neg (by simpa using hk), coef_filter h L]
      simp only [coef]; rw [if_neg (by omega)]; omega
    · rw [List.filter_cons_of_pos (by simpa using hk)]
      simp only [coef, coef_filter h L]

theorem weigh_zero (y : Vec) : ∀ (n : Nat) (L : List (Int × Nat)), (∀ p ∈ L, p.2 < n) → (∀ i < n, coef i L = 0) → weigh L y = 0
  | 0, [], _, _ => rfl
  | 0, p :: _, h, _ => by have := h p (by simp); omega
  | n + 1, L, h, h0 => by
    rw [weigh_drop n y L, h0 n (by omega), weigh_zero y n _ (fun p hp => ?_) (fun i hi => ?_)]
    · simp only [Rat.intCast_zero]; grind
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
      have := h p h1; simp at h2; omega
    · rw [coef_filter (by omega)]; exact h0 i (by omega)

/-- The form with `v` in one place, as a sum over edges. -/
def slopes (v : List Int) : List Coloured → List (Int × Nat)
  | [] => []
  | C :: R =>
    let c := C.sign * (v.getD C.a 0 - v.getD C.c 0)
    (c, C.a) :: (-c, C.c) :: slopes v R

theorem slopes_spec (v : List Int) (y : Vec) : ∀ A : List Coloured, goeritz A (vec v) y = weigh (slopes v A) y
  | [] => rfl
  | C :: R => by
    simp only [goeritz, slopes, weigh, slopes_spec v y R, Coloured.term, vec, Rat.intCast_neg, Rat.intCast_mul, Rat.intCast_sub]
    grind

/-- Multiples of differences between edges that carry the same number. -/
def spread : List (Int × Nat × Nat) → List (Int × Nat)
  | [] => []
  | (c, p, q) :: L => (-c, p) :: (c, q) :: spread L

theorem spread_zero {y : Vec} : ∀ {L : List (Int × Nat × Nat)}, (∀ x ∈ L, y x.2.1 = y x.2.2) → weigh (spread L) y = 0
  | [], _ => rfl
  | (c, p, q) :: L, h => by
    have h1 : y p = y q := h (c, p, q) (by simp)
    have ih := spread_zero (y := y) (L := L) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [spread, weigh, ih, h1, Rat.intCast_neg]; grind

/-- Evidence that `X` has slope `N`: the colouring, the numbering `v`, differences `ds` that add up to the form with `v` in one
place, and paths as in `Temp.steep`. -/
def slopeOk (X : Diagram) (N : Int) (bits : Bits) (v : List Int) (ds : List (Int × Nat × Nat)) (low high : List Nat) : Bool :=
  let A := paint X bits
  let W := corners true A
  let L := slopes v A ++ spread ds
  let n := 4 * X.length
  bits.length == X.length &&
  ((List.range n).all fun s => (List.range n).all fun t => s == t || edge X s != edge X t || (endAt bits t).1 == !(endAt bits s).1) &&
  ((List.range n).all fun s => 4 ≤ edge X s || (endAt bits s).1 == (edge X s == 0 || edge X s == 3)) &&
  A.all (flatOn v) && (v.getD 0 0 == 1 && v.getD 1 0 == 0 && v.getD 2 0 == 1 && v.getD 3 0 == 0) &&
  (ds.all fun x => (x.2.1 == 0 && x.2.2 == 1) || W.contains x.2) &&
  (L.all fun p => p.2 < n) && ((List.range n).all fun i => coef i L == 0) && intForm A v v == -N &&
  (low.head? == some 0 && low.getLast? == some 2 && isPath W low) &&
  (high.head? == some 1 && high.getLast? == some 3 && isPath W high)

theorem slope_of_check {X : Diagram} {N : Int} {bits : Bits} {v : List Int} {ds : List (Int × Nat × Nat)} {low high : List Nat}
    (h : slopeOk X N bits v ds low high = true) : Slope X N := by
  simp only [slopeOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨⟨v0, v1⟩, v2⟩, v3⟩, h5⟩, h6⟩, h7⟩, h8⟩, ⟨l1, l2⟩, l3⟩, ⟨u1, u2⟩, u3⟩ := h
  refine ⟨bits, vec v, ⟨h1, fun s hs t ht hne he => ?_, fun s hs he => ?_⟩, space_vec h4, ?_, fun y hy h01 => ?_, ?_, fun y hy =>
    ⟨level_path hy l1 l2 l3, level_path hy u1 u2 u3⟩⟩
  · have := List.all_eq_true.mp (List.all_eq_true.mp h2 s (List.mem_range.mpr hs)) t (List.mem_range.mpr ht)
    simpa [hne, he] using this
  · have := List.all_eq_true.mp h3 s (List.mem_range.mpr hs)
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact this.resolve_left (by omega)
  · simp only [vec, v0, v1, v2, v3]; exact ⟨rfl, rfl, rfl, rfl⟩
  · have hz := weigh_zero y (4 * X.length) (slopes v (paint X bits) ++ spread ds)
      (fun p hp => by simpa using List.all_eq_true.mp h6 p hp)
      (fun i hi => by simpa using List.all_eq_true.mp h7 i (List.mem_range.mpr hi))
    rw [weigh_append, spread_zero fun x hx => ?_, ← slopes_spec] at hz
    · grind
    · have := List.all_eq_true.mp h5 x hx
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at this
      rcases this with ⟨h, h'⟩ | h
      · rw [h, h']; exact h01
      · exact corners_const (w := true) (o := true) (by rw [flip_true]; exact hy) _ h
  · rw [goeritz_vec, h8, Rat.intCast_neg]

end KnotCert
