import KnotCert.TangleT
import KnotCert.TangleF
import KnotCert.TangleL
import KnotCert.TangleS
import KnotCert.Arms

/-!
# Any tangle in the free spot of the partners of 3_1 and 4_1

`RT X` is the partner of the trefoil from `results/certificates/family_3_1_10_6.json` with the tangle `X` in the free spot.
`KT X`, `LT X` and `ST X` are the partners of 4_1 from `family_4_1_9_10.json`, `family_4_1_13a1475.json` and
`family_4_1_13a1295.json`. `T_tangle`, `F_tangle`, `L_tangle` and `S_tangle`: if `k` changes undo the closed
tangle `tie X`, then `3 + k` undo the sum of the trefoil (mirror `k3_1`) with `RT X`, and the sums of 4_1 with `KT X`,
`LT X` and `ST X`. Nothing is assumed.

In docs/families.md the knots are called R(X), K(X), L(X) and T(X). A row of slope `n` gives R_n, K_n
and T_n, but L_(-n).

3_1 and 4_1 need one change, so the sum fails to add as soon as the partner needs three: `T_tangle_fails`,
`F_tangle_fails`, `L_tangle_fails` and `S_tangle_fails`. That is a hypothesis there. The signature gives at most 2, and the proofs of 3 use
Donaldson's theorem.
-/

namespace KnotCert

/-- From a route for the sum with a gap to a theorem about every tangle. -/
theorem any_tangle {T B : Temp} {d : Diagram} {M x y n : Nat} (hT : T.ways.seals around T M = true)
    (h1 : 1 ∈ labels T.rest) (hB : T.sum d = B) (hM : B.below (M + (labels d).foldl max 0) = true)
    (hF : M + (labels d).foldl max 0 ≤ 60) (hx : x < 60) (hy : y < 60) (hxy : x ≠ y)
    (route : ∀ {X : Diagram} {c o₁ o₂ : Bool} {zb : Bits}, Fitting around X c o₁ o₂ zb → ∀ {e : Nat}
      {c' o₁' o₂' : Bool} {zb' : Bits}, Fitting shut X c' o₁' o₂' zb' →
      Unknots (Temp.plug ⟨[], x, x, y, y⟩ 60 X) (0 + e) → Unknots (B.plug 60 X) (n + e))
    {X : Diagram} (hX : IsTangle X) (hK : IsKnot (T.plug M X)) (hD : IsKnot (tie X)) {k : Nat} (h : Unknots (tie X) k) :
    Unknots (connectedSum d (T.plug M X)) (n + k) := by
  obtain ⟨c, o₁, o₂, zb, f⟩ := split around_fine (W := T.ways)
    (by have := hT; simp only [Ways.seals, Bool.and_eq_true] at this; exact this.1) hX hK
  obtain ⟨c', o₁', o₂', zb', f'⟩ := tie_fits hX hD
  rw [Temp.sum_plug _ _ _ _ h1, hB]
  refine .equivalent (plug_from hM hF X) (route f f' ?_)
  rw [Nat.zero_add]
  exact .equivalent (tie_as hx hy hxy (by decide) X) h

/-! ## Rows of crossings -/

/-- One crossing as a tangle, of slope -1. -/
def rung : Diagram := [(0, 2, 3, 1)]

theorem rung_tangle : IsTangle rung := isTangle_of (by decide +kernel)
theorem rung_tie : IsKnot (tie rung) := isKnot_of (findLayout (tie rung)) (by decide +kernel)
theorem rung_free : Unknots (tie rung) 0 :=
  undoes_sound (c := [.move (.r1 0 3)]) (by decide +kernel) (by decide +kernel) (.round 0)

theorem rung_slope : Slope rung ((-1 : Int) : Rat) :=
  slope_of_check (bits := [(true, true, true)]) (v := [1, 0, 1, 0]) (ds := [(-1, 3, 1), (1, 0, 1)])
    (low := [0, 2]) (high := [1, 3]) (by decide +kernel)

/-- A row of crossings of slope `n`. -/
def rungs (n : Int) : Diagram := beside rung (n + 1)

/-- Rows fit a template if one crossing does, and joining their ends undoes them. -/
theorem row_seed {T : Temp} {M : Nat} (hT : T.winds M = true) (h : IsKnot (T.plug M rung)) (n : Int) :
    Seed T M (rungs n) n := by
  have := (Seed.mk (T := T) (M := M) rung_tangle h rung_tie rung_free rung_slope).beside hT (n + 1)
  rwa [show (-1 : Int) + (n + 1) = n by omega] at this

/-! ## The trefoil -/

/-- The partner of the trefoil with a tangle in its free spot. -/
def RT (X : Diagram) : Diagram := TangleT.outside.plug 27 X

/-- For every tangle `X`: if `k` changes undo `tie X`, then `3 + k` undo the sum of the trefoil with `RT X`. -/
theorem T_tangle {X : Diagram} (hX : IsTangle X) (hR : IsKnot (RT X)) (hD : IsKnot (tie X)) {k : Nat}
    (h : Unknots (tie X) k) : Unknots (connectedSum (mirror Lower.k3_1) (RT X)) (3 + k) :=
  any_tangle (T := TangleT.outside) (B := TangleT.bare) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) TangleT.to_tie hX hR hD h

/-- The trefoil fails to add with `RT X` whenever joining the ends of `X` gives the round unknot and `RT X` needs three
changes. That it needs three is a hypothesis. -/
theorem T_tangle_fails {X : Diagram} (hX : IsTangle X) (hR : IsKnot (RT X)) (hD : IsKnot (tie X))
    (h : Unknots (tie X) 0) (h3 : ∀ k, Unknots (RT X) k → 3 ≤ k) :
    Fails (mirror Lower.k3_1) (RT X) (connectedSum (mirror Lower.k3_1) (RT X)) :=
  ⟨3, T_tangle hX hR hD h, fun a b ha hb => by have := Lower.needs_mirror_3_1 ha; have := h3 b hb; omega⟩

theorem T_row (n : Int) : Seed TangleT.outside 27 (rungs n) n :=
  row_seed (by decide +kernel) (isKnot_of (findLayout (RT rung)) (by decide +kernel)) n

/-- Three changes undo the sum of the trefoil with every member of its two-bridge family. -/
theorem T_family (n : Int) : Unknots (connectedSum (mirror Lower.k3_1) (RT (rungs n))) 3 :=
  T_tangle (T_row n).tangle (T_row n).knot (T_row n).tied (T_row n).free

/-- The trefoil fails to add with every member that needs three changes. -/
theorem T_family_fails (n : Int) (h3 : ∀ k, Unknots (RT (rungs n)) k → 3 ≤ k) :
    Fails (mirror Lower.k3_1) (RT (rungs n)) (connectedSum (mirror Lower.k3_1) (RT (rungs n))) :=
  T_tangle_fails (T_row n).tangle (T_row n).knot (T_row n).tied (T_row n).free h3

/-- The same with the tangle `cross` of two and three crossings and any number of twists. For these the partner is not a
two-bridge knot. -/
theorem T_cross (n : Int) : Unknots (connectedSum (mirror Lower.k3_1) (RT (beside cross n))) 3 :=
  have s := (Seed.mk (T := TangleT.outside) (M := 27) cross_tangle
    (isKnot_of (findLayout (RT cross)) (by decide +kernel)) cross_tie cross_free cross_slope).beside (by decide +kernel) n
  T_tangle s.tangle s.knot s.tied s.free

/-! ## 4_1 -/

/-- The partner of 4_1 with a tangle in its free spot. -/
def KT (X : Diagram) : Diagram := TangleF.outside.plug 25 X

/-- For every tangle `X`: if `k` changes undo `tie X`, then `3 + k` undo the sum of 4_1 with `KT X`. -/
theorem F_tangle {X : Diagram} (hX : IsTangle X) (hR : IsKnot (KT X)) (hD : IsKnot (tie X)) {k : Nat}
    (h : Unknots (tie X) k) : Unknots (connectedSum Lower.k4_1 (KT X)) (3 + k) :=
  any_tangle (T := TangleF.outside) (B := TangleF.bare) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) TangleF.to_tie hX hR hD h

/-- 4_1 fails to add with `KT X` whenever joining the ends of `X` gives the round unknot and `KT X` needs three
changes. That it needs three is a hypothesis. -/
theorem F_tangle_fails {X : Diagram} (hX : IsTangle X) (hR : IsKnot (KT X)) (hD : IsKnot (tie X))
    (h : Unknots (tie X) 0) (h3 : ∀ k, Unknots (KT X) k → 3 ≤ k) :
    Fails Lower.k4_1 (KT X) (connectedSum Lower.k4_1 (KT X)) :=
  ⟨3, F_tangle hX hR hD h, fun a b ha hb => by have := Lower.needs_4_1 ha; have := h3 b hb; omega⟩

theorem F_row (n : Int) : Seed TangleF.outside 25 (rungs n) n :=
  row_seed (by decide +kernel) (isKnot_of (findLayout (KT rung)) (by decide +kernel)) n

/-- Three changes undo the sum of 4_1 with every member of its two-bridge family. -/
theorem F_family (n : Int) : Unknots (connectedSum Lower.k4_1 (KT (rungs n))) 3 :=
  F_tangle (F_row n).tangle (F_row n).knot (F_row n).tied (F_row n).free

/-- 4_1 fails to add with every member that needs three changes. -/
theorem F_family_fails (n : Int) (h3 : ∀ k, Unknots (KT (rungs n)) k → 3 ≤ k) :
    Fails Lower.k4_1 (KT (rungs n)) (connectedSum Lower.k4_1 (KT (rungs n))) :=
  F_tangle_fails (F_row n).tangle (F_row n).knot (F_row n).tied (F_row n).free h3

/-- The same with the tangle `cross` of two and three crossings and any number of twists. For these the partner is not a
two-bridge knot. -/
theorem F_cross (n : Int) : Unknots (connectedSum Lower.k4_1 (KT (beside cross n))) 3 :=
  have s := (Seed.mk (T := TangleF.outside) (M := 25) cross_tangle
    (isKnot_of (findLayout (KT cross)) (by decide +kernel)) cross_tie cross_free cross_slope).beside (by decide +kernel) n
  F_tangle s.tangle s.knot s.tied s.free

/-! ## A second family for 4_1 -/

/-- The second partner of 4_1 with a tangle in its free spot. -/
def LT (X : Diagram) : Diagram := TangleL.outside.plug 25 X

/-- For every tangle `X`: if `k` changes undo `tie X`, then `3 + k` undo the sum of 4_1 with `LT X`. -/
theorem L_tangle {X : Diagram} (hX : IsTangle X) (hR : IsKnot (LT X)) (hD : IsKnot (tie X)) {k : Nat}
    (h : Unknots (tie X) k) : Unknots (connectedSum Lower.k4_1 (LT X)) (3 + k) :=
  any_tangle (T := TangleL.outside) (B := TangleL.bare) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) TangleL.to_tie hX hR hD h

/-- 4_1 fails to add with `LT X` whenever joining the ends of `X` gives the round unknot and `LT X` needs three
changes. That it needs three is a hypothesis. -/
theorem L_tangle_fails {X : Diagram} (hX : IsTangle X) (hR : IsKnot (LT X)) (hD : IsKnot (tie X))
    (h : Unknots (tie X) 0) (h3 : ∀ k, Unknots (LT X) k → 3 ≤ k) :
    Fails Lower.k4_1 (LT X) (connectedSum Lower.k4_1 (LT X)) :=
  ⟨3, L_tangle hX hR hD h, fun a b ha hb => by have := Lower.needs_4_1 ha; have := h3 b hb; omega⟩

theorem L_row (n : Int) : Seed TangleL.outside 25 (rungs n) n :=
  row_seed (by decide +kernel) (isKnot_of (findLayout (LT rung)) (by decide +kernel)) n

/-- Three changes undo the sum of 4_1 with every member of its two-bridge family. -/
theorem L_family (n : Int) : Unknots (connectedSum Lower.k4_1 (LT (rungs n))) 3 :=
  L_tangle (L_row n).tangle (L_row n).knot (L_row n).tied (L_row n).free

/-- 4_1 fails to add with every member that needs three changes. -/
theorem L_family_fails (n : Int) (h3 : ∀ k, Unknots (LT (rungs n)) k → 3 ≤ k) :
    Fails Lower.k4_1 (LT (rungs n)) (connectedSum Lower.k4_1 (LT (rungs n))) :=
  L_tangle_fails (L_row n).tangle (L_row n).knot (L_row n).tied (L_row n).free h3

/-- The same with the tangle `cross` of two and three crossings and any number of twists. For these the partner is not a
two-bridge knot. -/
theorem L_cross (n : Int) : Unknots (connectedSum Lower.k4_1 (LT (beside cross n))) 3 :=
  have s := (Seed.mk (T := TangleL.outside) (M := 25) cross_tangle
    (isKnot_of (findLayout (LT cross)) (by decide +kernel)) cross_tie cross_free cross_slope).beside (by decide +kernel) n
  L_tangle s.tangle s.knot s.tied s.free

/-! ## A third family for 4_1 -/

/-- The third partner of 4_1 with a tangle in its free spot. -/
def ST (X : Diagram) : Diagram := TangleS.outside.plug 27 X

/-- For every tangle `X`: if `k` changes undo `tie X`, then `3 + k` undo the sum of 4_1 with `ST X`. -/
theorem S_tangle {X : Diagram} (hX : IsTangle X) (hR : IsKnot (ST X)) (hD : IsKnot (tie X)) {k : Nat}
    (h : Unknots (tie X) k) : Unknots (connectedSum Lower.k4_1 (ST X)) (3 + k) :=
  any_tangle (T := TangleS.outside) (B := TangleS.bare) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) TangleS.to_tie hX hR hD h

/-- 4_1 fails to add with `ST X` whenever joining the ends of `X` gives the round unknot and `ST X` needs three
changes. That it needs three is a hypothesis. -/
theorem S_tangle_fails {X : Diagram} (hX : IsTangle X) (hR : IsKnot (ST X)) (hD : IsKnot (tie X))
    (h : Unknots (tie X) 0) (h3 : ∀ k, Unknots (ST X) k → 3 ≤ k) :
    Fails Lower.k4_1 (ST X) (connectedSum Lower.k4_1 (ST X)) :=
  ⟨3, S_tangle hX hR hD h, fun a b ha hb => by have := Lower.needs_4_1 ha; have := h3 b hb; omega⟩

theorem S_row (n : Int) : Seed TangleS.outside 27 (rungs n) n :=
  row_seed (by decide +kernel) (isKnot_of (findLayout (ST rung)) (by decide +kernel)) n

/-- Three changes undo the sum of 4_1 with every member of its two-bridge family. -/
theorem S_family (n : Int) : Unknots (connectedSum Lower.k4_1 (ST (rungs n))) 3 :=
  S_tangle (S_row n).tangle (S_row n).knot (S_row n).tied (S_row n).free

/-- 4_1 fails to add with every member that needs three changes. -/
theorem S_family_fails (n : Int) (h3 : ∀ k, Unknots (ST (rungs n)) k → 3 ≤ k) :
    Fails Lower.k4_1 (ST (rungs n)) (connectedSum Lower.k4_1 (ST (rungs n))) :=
  S_tangle_fails (S_row n).tangle (S_row n).knot (S_row n).tied (S_row n).free h3

/-- The same with the tangle `cross` of two and three crossings and any number of twists. For these the partner is not a
two-bridge knot. -/
theorem S_cross (n : Int) : Unknots (connectedSum Lower.k4_1 (ST (beside cross n))) 3 :=
  have s := (Seed.mk (T := TangleS.outside) (M := 27) cross_tangle
    (isKnot_of (findLayout (ST cross)) (by decide +kernel)) cross_tie cross_free cross_slope).beside (by decide +kernel) n
  S_tangle s.tangle s.knot s.tied s.free

end KnotCert
