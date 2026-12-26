import KnotCert.Needs3
import KnotCert.Spots

/-!
# The two-bridge families of partners of 3_1 and 4_1, from one published theorem

`L_even`: 4_1 fails to add with L_n for every even `n ≥ 6`. `K_even`: the same for the published family K_n. `R_all`: the
trefoil fails to add with the published R_n for every `n ≥ 7`. All three assume `OwensDonaldson` (Crowd.lean) and
nothing else. In Spots.lean the same statements assume for each knot that it needs three changes.
-/

namespace KnotCert

theorem row_snoc (u : Bool) (r t a b : Nat) : ∀ (ls : List Pair) (l h : Nat),
    row u l h r t (ls ++ [(a, b)]) = row u l h a b ls ++ [col u a r t b]
  | [], _, _ => rfl
  | (c, d) :: ls, l, h => by simp only [List.cons_append, row, row_snoc u r t a b ls c d]

/-- Twisting one crossing gives a row, up to the order of the crossings. -/
theorem plug_twists (u : Bool) : ∀ (k : Nat) (T : Temp) (M : Nat), T.below M = true →
    ∃ ls, NewPairs M ls ∧ ls.length = k ∧ (T.plug M (twists u [col u 0 2 3 1] k)).Perm (T.fill u ls)
  | 0, T, M, _ => ⟨[], ⟨by simp [flat], by simp [flat]⟩, rfl, by
      have : T.plug M (twists u [col u 0 2 3 1] 0) = T.fill u [] := by cases u <;> rfl
      rw [this]⟩
  | k + 1, T, M, h => by
    obtain ⟨hR, hl, hh, hr, ht⟩ := Temp.below_iff.mp h
    obtain ⟨ls, ⟨h1, h2⟩, h3, h4⟩ := plug_twists u k (T.twisted u M) (M + 6) (Temp.below_iff.mpr ⟨fun x hx => by
      have : x ∈ labels T.rest ∨ x ∈ labels [col u (M + 4) T.r T.t (M + 5)] := by
        simpa only [Temp.twisted, labels_append, List.mem_append] using hx
      rcases this with h | h
      · have := hR x h; omega
      · rw [mem_col] at h; omega, by simp only [Temp.twisted]; omega, by simp only [Temp.twisted]; omega,
      by simp only [Temp.twisted]; omega, by simp only [Temp.twisted]; omega⟩)
    refine ⟨ls ++ [(M + 4, M + 5)], ⟨?_, fun x hx => ?_⟩, by simp [h3], ?_⟩
    · rw [flat_append]
      refine List.nodup_append.mpr ⟨h1, by simp [flat], fun x hx y hy e => ?_⟩
      have := h2 x hx; simp [flat] at hy; omega
    · rw [flat_append] at hx
      rcases List.mem_append.mp hx with h | h
      · have := h2 x h; omega
      · simp [flat] at h; omega
    · rw [twists, plug_twist]
      refine h4.trans ?_
      rw [Temp.fill, Temp.fill, row_snoc, Temp.twisted, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm

/-- A template that passes the check needs three changes for every long row. -/
theorem Temp.twists_need {T : Temp} {u three : Bool} {M : Nat} {L : Layout} {rows : List OuterRow} {p a b : Nat} {ks : List (Nat × Nat)}
    {paths : List (List Nat)} {B : Nat} {G : List (List Int)} (h : T.crowded u three M L rows p a b ks paths B G = true)
    (OD : OwensDonaldson) (hM : T.below M = true) {k : Nat} (hk : k % 2 = if three then 0 else 1) (hB : B ≤ k) {n : Nat}
    (hn : Unknots (T.plug M (twists u [col u 0 2 3 1] k)) n) : 3 ≤ n := by
  obtain ⟨ls, h1, h2, h3⟩ := plug_twists u k T M hM
  exact T.needs_three OD h h1 (by rw [h2]; exact hk) (by omega) (.equivalent (.symm (equiv_perm h3)) hn)

/-! ## Rows of the other kind -/

/-- One crossing as a tangle, of slope 1. -/
def strut : Diagram := [col false 0 2 3 1]

/-- A row of `k + 1` crossings, of slope `k + 1`. -/
def struts (k : Nat) : Diagram := twists false strut k

theorem strut_tangle : IsTangle strut := isTangle_of (by decide +kernel)
theorem strut_tie : IsKnot (tie strut) := isKnot_of (findLayout (tie strut)) (by decide +kernel)
theorem strut_free : Unknots (tie strut) 0 :=
  undoes_sound (c := [.move (.r1 0 2)]) (by decide +kernel) (by decide +kernel) (.round 0)

theorem strut_slope : Slope strut ((1 : Int) : Rat) :=
  slope_of_check (bits := [(false, true, true)]) (v := [1, 0, 1, 0]) (ds := [(1, 0, 2), (-1, 0, 1)])
    (low := [0, 2]) (high := [1, 3]) (by decide +kernel)

theorem struts_seed {T : Temp} {M : Nat} (hT : T.winds M = true) (h : IsKnot (T.plug M strut)) (k : Nat) :
    ∃ N, Seed T M (struts k) N :=
  ⟨_, (Seed.mk (T := T) (M := M) strut_tangle h strut_tie strut_free strut_slope).twists hT false k⟩

theorem rungs_neg (k : Nat) : rungs (-((k + 1 : Nat) : Int)) = twists true [col true 0 2 3 1] k := by
  match k with
  | 0 => rfl
  | k + 1 =>
    show beside rung (-((k + 1 + 1 : Nat) : Int) + 1) = _
    rw [show -((k + 1 + 1 : Nat) : Int) + 1 = Int.negSucc k by omega]; rfl

/-! ## The families -/

/-- L_n needs three changes, for every even `n ≥ 6`. -/
theorem L_needs (OD : OwensDonaldson) {n : Nat} (hn : n % 2 = 0) (h6 : 6 ≤ n) {k : Nat} (hk : Unknots (LT (rungs (-n))) k) :
    3 ≤ k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [rungs_neg] at hk
  exact Temp.twists_need Needs3.crowdedL OD (by decide) (by simp; omega) (by omega) hk

/-- **4_1 fails to add with L_n for every even `n ≥ 6`**, if `OwensDonaldson` holds. -/
theorem L_even (OD : OwensDonaldson) {n : Nat} (hn : n % 2 = 0) (h6 : 6 ≤ n) :
    Fails Lower.k4_1 (LT (rungs (-n))) (connectedSum Lower.k4_1 (LT (rungs (-n)))) :=
  L_family_fails _ fun _ hk => L_needs OD hn h6 hk

/-- K_n (the row `struts (n - 1)` has `n` crossings) needs three changes, for every even `n ≥ 6`. -/
theorem K_needs (OD : OwensDonaldson) {n : Nat} (hn : n % 2 = 0) (h6 : 6 ≤ n) {k : Nat} (hk : Unknots (KT (struts (n - 1))) k) :
    3 ≤ k :=
  Temp.twists_need Needs3.crowdedK OD (by decide) (by simp; omega) (by omega) hk

/-- 4_1 fails to add with K_n for every even `n ≥ 6`, if `OwensDonaldson` holds. -/
theorem K_even (OD : OwensDonaldson) {n : Nat} (hn : n % 2 = 0) (h6 : 6 ≤ n) :
    Fails Lower.k4_1 (KT (struts (n - 1))) (connectedSum Lower.k4_1 (KT (struts (n - 1)))) := by
  obtain ⟨_, s⟩ := struts_seed (T := TangleF.outside) (M := 25) (by decide +kernel)
    (isKnot_of (findLayout (KT strut)) (by decide +kernel)) (n - 1)
  exact F_tangle_fails s.tangle s.knot s.tied s.free fun _ hk => K_needs OD hn h6 hk

/-- R_n needs three changes, for every `n ≥ 7`. -/
theorem R_needs (OD : OwensDonaldson) {n : Nat} (h7 : 7 ≤ n) {k : Nat} (hk : Unknots (RT (struts (n - 1))) k) : 3 ≤ k := by
  by_cases hn : n % 2 = 0
  · exact Temp.twists_need Needs3.crowdedR OD (by decide) (by simp; omega) (by omega) hk
  · exact Temp.twists_need Needs3.crowdedRO OD (by decide) (by simp; omega) (by omega) hk

/-- The trefoil fails to add with R_n for every `n ≥ 7`, if `OwensDonaldson` holds. -/
theorem R_all (OD : OwensDonaldson) {n : Nat} (h7 : 7 ≤ n) :
    Fails (mirror Lower.k3_1) (RT (struts (n - 1))) (connectedSum (mirror Lower.k3_1) (RT (struts (n - 1)))) := by
  obtain ⟨_, s⟩ := struts_seed (T := TangleT.outside) (M := 27) (by decide +kernel)
    (isKnot_of (findLayout (RT strut)) (by decide +kernel)) (n - 1)
  exact T_tangle_fails s.tangle s.knot s.tied s.free fun _ hk => R_needs OD h7 hk

end KnotCert
