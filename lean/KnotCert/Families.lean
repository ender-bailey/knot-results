import KnotCert.FamilyP
import KnotCert.FamilyQ
import KnotCert.TwoBridge

/-!
# Two infinite families that fail to add with the knot 5_1

`P n` is the two-bridge knot `(17 - 48 n)/48` and `Q n` is `(41 - 112 n)/112`, for every whole
number `n` (see `conway` for the convention). (`P 0` is 8_2, `P 1` is 9_8, `P (-1)` is 11a_140, `Q 0` is 9_20, `Q 1` is 10_41 and
`Q (-1)` is 12a_541, each with one particular mirror image. The names come from
SnapPy and are not part of the proof.)

* `P_sum`, `Q_sum`: three crossing changes undo the sum with 5_1, for every `n`.
* `P_fails`, `Q_fails`: for `n ≤ 0` the unknotting numbers fail to add. Nothing is assumed.
* `P_fails_all`, `Q_fails_all`: the same for every `n`, assuming the theorem of Kanenobu and
  Murakami in the form `KanenobuMurakami` below, which is not proved here.
-/

namespace KnotCert

/-- If the sum with a gap can be undone for every row, so can every sum in the family. -/
theorem sum_family {d : Diagram} {bs : List Int} {M n : Nat} (h1 : 1 ∈ labels (gap bs).rest)
    (hM : M ≤ (tangle bs false).next + (labels d).foldl max 0)
    (h0 : Unknots (connectedSum d (gap bs).close) n)
    (h : ∀ (u : Bool) (ls : List Pair), NewPairs M ls → Unknots (((gap bs).sum d).fill u ls) n) (a : Int) :
    Unknots (connectedSum d (conway (a :: bs))) n := by
  simp only [conway, Temp.put]
  split
  · exact h0
  · rw [Temp.sum_fill _ _ _ _ h1]
    refine h _ _ ⟨(shift_new (between_new _ _)).1, fun x hx => ?_⟩
    rw [flat_map] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := between_low hy; omega

def P (n : Int) : Diagram := conway [1 - n, -1, -1, -1, -4, -1, -2]

def Q (n : Int) : Diagram := conway [-n, 2, 1, 2, 1, 2, 1, 2]

/-! ## Three changes are enough -/

theorem P_rows (u : Bool) (ls : List Pair) (h : NewPairs 33 ls) : Unknots (FamilyP.bare.fill u ls) 3 := by
  cases u with
  | false =>
    have e := between_length 60 ls.length
    refine .equivalent (Temp.renamed (M := 33) (by decide) _ h ((between_new ls.length 60).mono (by decide)) e.symm) ?_
    refine FamilyP.to_thick (between_new _ _) (.equivalent (.symm (absorb_right FamilyP.start.rest false 32 30 33 34 35 36 _)) ?_)
    have h2 : NewPairs 35 (between 60 ls.length ++ [(35, 36)]) := (between_new ls.length 60).snoc (by decide)
    refine .equivalent (Temp.renamed (M := 35) (by decide) _ h2 ((between_new (ls.length + 1) 60).mono (by decide)) ?_)
      (FamilyP.all_rows (between_new _ _))
    simp [between_length]
  | true =>
    cases ls with
    | nil => exact FamilyP.one
    | cons p ls =>
      have h2 : NewPairs 33 (between 60 ls.length ++ [(33, 34)]) := (between_new ls.length 60).snoc (by decide)
      refine .equivalent (Temp.renamed (M := 33) (by decide) _ h h2 (by simp [between_length])) ?_
      exact .equivalent (absorb_right FamilyP.bare.rest true 32 30 31 12 33 34 _) (FamilyP.all_rows (between_new _ _))

theorem Q_rows (u : Bool) (ls : List Pair) (h : NewPairs 35 ls) : Unknots (FamilyQ.bare.fill u ls) 3 := by
  cases u with
  | true =>
    have e := between_length 60 ls.length
    refine .equivalent (Temp.renamed (M := 35) (by decide) _ h ((between_new ls.length 60).mono (by decide)) e.symm) ?_
    refine FamilyQ.to_thick (between_new _ _) (.equivalent (.symm (absorb_left FamilyQ.start.rest true 35 36 33 11 37 38 _)) ?_)
    have h2 : NewPairs 37 ((37, 38) :: between 60 ls.length) := (between_new ls.length 60).cons (by decide)
    refine .equivalent (Temp.renamed (M := 37) (by decide) _ h2 ((between_new (ls.length + 1) 60).mono (by decide)) ?_)
      (FamilyQ.all_rows (between_new _ _))
    simp [between_length]
  | false =>
    cases ls with
    | nil => exact FamilyQ.one
    | cons p ls =>
      have h2 : NewPairs 35 ((35, 36) :: between 60 ls.length) := (between_new ls.length 60).cons (by decide)
      refine .equivalent (Temp.renamed (M := 35) (by decide) _ h h2 (by simp [between_length])) ?_
      exact .equivalent (absorb_left FamilyQ.bare.rest false 34 30 33 11 35 36 _) (FamilyQ.all_rows (between_new _ _))

/-- Three crossing changes undo the sum of 5_1 and `P n`, for every whole number `n`. -/
theorem P_sum (n : Int) : Unknots (connectedSum Lower.k5_1 (P n)) 3 :=
  sum_family (M := 33) (by decide) (by decide)
    ((show connectedSum Lower.k5_1 (gap [-1, -1, -1, -4, -1, -2]).close = FamilyP.bare.close by decide +kernel) ▸ FamilyP.none)
    ((show (gap [-1, -1, -1, -4, -1, -2]).sum Lower.k5_1 = FamilyP.bare by decide +kernel) ▸ P_rows) _

/-- Three crossing changes undo the sum of 5_1 and `Q n`, for every whole number `n`. -/
theorem Q_sum (n : Int) : Unknots (connectedSum Lower.k5_1 (Q n)) 3 :=
  sum_family (M := 35) (by decide) (by decide)
    ((show connectedSum Lower.k5_1 (gap [2, 1, 2, 1, 2, 1, 2]).close = FamilyQ.bare.close by decide +kernel) ▸ FamilyQ.none)
    ((show (gap [2, 1, 2, 1, 2, 1, 2]).sum Lower.k5_1 = FamilyQ.bare by decide +kernel) ▸ Q_rows) _

/-! ## The partner needs two, for n ≤ 0: from the signature -/

theorem P_needs {n : Int} (hn : n ≤ 0) {k : Nat} (h : Unknots (P n) k) : 2 ≤ k := by
  simp only [P, conway, Temp.put] at h
  rw [if_neg (by omega), decide_eq_true (show 0 < 1 - n by omega),
    show gap [-1, -1, -1, -4, -1, -2] = FamilyP.partner by decide +kernel] at h
  exact FamilyP.needs_rows (between_new _ _) h

theorem Q_needs {n : Int} (hn : n ≤ 0) {k : Nat} (h : Unknots (Q n) k) : 2 ≤ k := by
  simp only [Q, conway, Temp.put] at h
  rw [show gap [2, 1, 2, 1, 2, 1, 2] = FamilyQ.partner by decide +kernel] at h
  split at h
  · exact FamilyQ.needs_none h
  · rw [decide_eq_true (show 0 < -n by omega)] at h
    exact FamilyQ.needs_rows (between_new _ _) h

theorem fails_of_needs {d e s : Diagram} (h : Unknots s 3) (hd : ∀ {k}, Unknots d k → 2 ≤ k)
    (he : ∀ {k}, Unknots e k → 2 ≤ k) : Fails d e s :=
  ⟨3, h, fun a b ha hb => by have := hd ha; have := he hb; omega⟩

/-- For every `n ≤ 0`, the unknotting numbers of 5_1 and `P n` do not add. No assumptions. -/
theorem P_fails {n : Int} (hn : n ≤ 0) : Fails Lower.k5_1 (P n) (connectedSum Lower.k5_1 (P n)) :=
  fails_of_needs (P_sum n) Lower.needs_5_1 (P_needs hn)

/-- For every `n ≤ 0`, the unknotting numbers of 5_1 and `Q n` do not add. No assumptions. -/
theorem Q_fails {n : Int} (hn : n ≤ 0) : Fails Lower.k5_1 (Q n) (connectedSum Lower.k5_1 (Q n)) :=
  fails_of_needs (Q_sum n) Lower.needs_5_1 (Q_needs hn)

/-! ## The partner needs two, for n ≥ 1: from a theorem that is not proved here -/

/-- One direction of the theorem of Kanenobu and Murakami (Proc. AMS 98, 1986, pp. 499-502): a
two-bridge knot `p/q` that one crossing change can undo passes `Test p q`.

Here the knot is given by a continued fraction `a + 1/(b + 1/(c + ...))` in which only `a` may
be zero, and the numerator must be odd (else it is a link of two circles) and at least 3 (else
it is the round unknot). This is a statement, not a proof. The theorems that need it say so. -/
def KanenobuMurakami : Prop :=
  ∀ (a : Int) (bs : List Int), (∀ b ∈ bs, b ≠ 0) → (fraction (a :: bs)).1 % 2 = 1 →
    3 ≤ (fraction (a :: bs)).1.natAbs → Unknots (conway (a :: bs)) 1 →
    Test (fraction (a :: bs)).1.natAbs (fraction (a :: bs)).2

theorem Unknots.spare {d : Diagram} {n : Nat} (h : Unknots d n) : Unknots d (n + 1) := by
  induction h with
  | round n => exact .round _
  | equivalent e _ ih => exact .equivalent e ih
  | change i _ ih => exact .change i ih

theorem two_of_not_one {d : Diagram} (h : ¬ Unknots d 1) {k : Nat} (hk : Unknots d k) : 2 ≤ k := by
  match k, hk with
  | 0, hk => exact absurd hk.spare h
  | 1, hk => exact absurd hk h
  | k + 2, _ => omega

theorem P_fraction (n : Int) : fraction [1 - n, -1, -1, -1, -4, -1, -2] = (17 - 48 * n, 48) := by
  rw [fraction, show fraction [-1, -1, -1, -4, -1, -2] = (48, -31) by decide]; exact Prod.ext (by dsimp only; omega) rfl

theorem Q_fraction (n : Int) : fraction [-n, 2, 1, 2, 1, 2, 1, 2] = (41 - 112 * n, 112) := by
  rw [fraction, show fraction [2, 1, 2, 1, 2, 1, 2] = (112, 41) by decide]; exact Prod.ext (by dsimp only; omega) rfl

theorem P_needs_of (KM : KanenobuMurakami) (n : Int) {k : Nat} (h : Unknots (P n) k) : 2 ≤ k := by
  rcases Int.lt_or_le 0 n with hn | hn
  · refine two_of_not_one (fun h1 => ?_) h
    have := KM (1 - n) [-1, -1, -1, -4, -1, -2] (by decide)
    rw [P_fraction] at this
    have := this (by dsimp only; omega) (by dsimp only; omega) h1
    rw [show (((17 - 48 * n).natAbs : Nat) : Int) = 48 * n - 17 by omega] at this
    exact no_test_P hn this
  · exact P_needs hn h

theorem Q_needs_of (KM : KanenobuMurakami) (n : Int) {k : Nat} (h : Unknots (Q n) k) : 2 ≤ k := by
  rcases Int.lt_or_le 0 n with hn | hn
  · refine two_of_not_one (fun h1 => ?_) h
    have := KM (-n) [2, 1, 2, 1, 2, 1, 2] (by decide)
    rw [Q_fraction] at this
    have := this (by dsimp only; omega) (by dsimp only; omega) h1
    rw [show (((41 - 112 * n).natAbs : Nat) : Int) = 112 * n - 41 by omega] at this
    exact no_test_Q hn this
  · exact Q_needs hn h

/-- For every whole number `n`, the unknotting numbers of 5_1 and `P n` do not add, if the
theorem of Kanenobu and Murakami holds as stated above. -/
theorem P_fails_all (KM : KanenobuMurakami) (n : Int) :
    Fails Lower.k5_1 (P n) (connectedSum Lower.k5_1 (P n)) :=
  fails_of_needs (P_sum n) Lower.needs_5_1 (P_needs_of KM n)

/-- For every whole number `n`, the unknotting numbers of 5_1 and `Q n` do not add, if the
theorem of Kanenobu and Murakami holds as stated above. -/
theorem Q_fails_all (KM : KanenobuMurakami) (n : Int) :
    Fails Lower.k5_1 (Q n) (connectedSum Lower.k5_1 (Q n)) :=
  fails_of_needs (Q_sum n) Lower.needs_5_1 (Q_needs_of KM n)

end KnotCert
