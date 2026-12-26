import KnotCert.Det

/-!
# Computing determinants

`chio` clears the first column with the first row and goes on with the rest. It never divides, so it gives the determinant
as a pair: `chio_spec` says that the second number times the determinant is the first.
-/

namespace KnotCert

def entry (L : List (List Int)) : Matrix := fun i j => (L.getD i []).getD j 0

/-- `p` times the row less a multiple of the first row `p :: r`, without its first entry, which is 0. -/
def clear (p : Int) (r : List Int) : List Int → List Int
  | [] => []
  | q :: s => List.zipWith (fun y x => p * y - q * x) s r

def chio : Nat → List (List Int) → Int × Int
  | n + 1, (p :: r) :: rows =>
    let (x, d) := chio n (rows.map (clear p r))
    (p * x, p ^ n * d)
  | _, _ => (1, 1)

theorem det_first : ∀ {n : Nat} {M : Matrix}, (∀ i < n, M (i + 1) 0 = 0) → det (n + 1) M = M 0 0 * det n (minor M 0)
  | 0, M, _ => by simp [det, sumTo, alt]
  | n + 1, M, h => by
    have h0 : ∀ j < n + 1, det (n + 1) (minor M (j + 1)) = 0 := fun j _ => by
      have e : ∀ i < n + 1, minor M (j + 1) i 0 = 0 := fun i hi => by
        have := h i hi; simpa [minor, skip] using this
      rw [det_first fun i hi => e (i + 1) (by omega), e 0 (by omega)]; simp
    rw [det, sumTo_front, sumTo_zero (fun j hj => by rw [h0 j hj]; simp)]
    simp [alt]

/-- Rows `1`, ..., `m` cleared with row 0. -/
def cleared (M : Matrix) (m : Nat) : Matrix := fun i j =>
  if 0 < i ∧ i ≤ m then M 0 0 * M i j + -M i 0 * M 0 j else M i j

theorem det_cleared (n : Nat) (M : Matrix) : ∀ m ≤ n, det (n + 1) (cleared M m) = M 0 0 ^ m * det (n + 1) M
  | 0, _ => by
    have : cleared M 0 = M := by funext i j; simp only [cleared]; rw [if_neg (by omega)]
    rw [this]; simp
  | m + 1, hm => by
    have e : cleared M (m + 1) = withRow (cleared M m) (m + 1) fun j => M 0 0 * M (m + 1) j + -M (m + 1) 0 * M 0 j := by
      funext i j; simp only [cleared, withRow]
      by_cases h : i = m + 1
      · subst h; simp
      · rw [if_neg h]
        by_cases h' : 0 < i ∧ i ≤ m
        · rw [if_pos h', if_pos (by omega)]
        · rw [if_neg h', if_neg (by omega)]
    have h0 : det (n + 1) (withRow (cleared M m) (m + 1) (M 0)) = 0 :=
      det_repeat (r := 0) (s := m + 1) (by omega) (by omega) (by omega) fun j _ => by simp [withRow, cleared]
    have h1 : withRow (cleared M m) (m + 1) (M (m + 1)) = cleared M m := by
      have : cleared M m (m + 1) = M (m + 1) := by funext j; simp only [cleared]; rw [if_neg (by omega)]
      rw [← this, withRow_self]
    rw [e, det_row (by omega), h0, det_scale (by omega), h1, det_cleared n M m (by omega), Int.pow_succ]; grind

theorem clear_entry {p : Int} {r s : List Int} {n : Nat} (hr : r.length = n) (hs : s.length = n + 1) {j : Nat} (hj : j < n) :
    (clear p r s).getD j 0 = p * s.getD (j + 1) 0 + -s.getD 0 0 * r.getD j 0 := by
  match s, hs with
  | q :: s, hs =>
    have hs' : s.length = n := by simpa using hs
    simp only [clear, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
    rw [List.getElem?_eq_getElem (by omega : j < s.length), List.getElem?_eq_getElem (by omega : j < r.length)]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [List.getElem?_eq_getElem (by omega : j < s.length)]; simp only [Option.getD_some]; grind

theorem chio_spec : ∀ (n : Nat) (L : List (List Int)), L.length = n → (∀ s ∈ L, s.length = n) →
    (chio n L).2 * det n (entry L) = (chio n L).1
  | 0, _, _, _ => by simp [chio, det]
  | n + 1, [], h, _ => by simp at h
  | n + 1, [] :: _, _, h => by have := h [] (by simp); simp at this
  | n + 1, (p :: r) :: rows, h1, h2 => by
    have hr : r.length = n := by have := h2 _ (List.mem_cons_self ..); simpa using this
    have hrows : ∀ s ∈ rows, s.length = n + 1 := fun s hs => h2 s (by simp [hs])
    have hl : rows.length = n := by simpa using h1
    have ih := chio_spec n (rows.map (clear p r)) (by simpa using hl) fun s hs => by
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
      match s', hrows s' hs' with
      | q :: t, ht => simp only [List.length_cons, Nat.add_right_cancel_iff] at ht; simp [clear, ht, hr]
    have hp : entry ((p :: r) :: rows) 0 0 = p := rfl
    have key := det_cleared n (entry ((p :: r) :: rows)) n (Nat.le_refl _)
    rw [det_first fun i hi => by simp only [cleared]; rw [if_pos (by omega)]; grind] at key
    have e : det n (minor (cleared (entry ((p :: r) :: rows)) n) 0) = det n (entry (rows.map (clear p r))) := by
      refine det_congr fun i hi j hj => ?_
      have hi' : i < rows.length := by omega
      simp only [minor, skip, Nat.not_lt_zero, if_false, cleared]
      rw [if_pos (by omega), hp]
      have e1 : (rows.map (clear p r)).getD i [] = clear p r (rows.getD i []) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]
      have e2 : (rows.getD i []).length = n + 1 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
        exact hrows _ (List.getElem_mem _)
      have e3 : ∀ k, entry ((p :: r) :: rows) (i + 1) k = (rows.getD i []).getD k 0 := fun k => by simp [entry]
      have e4 : entry ((p :: r) :: rows) 0 (j + 1) = r.getD j 0 := by simp [entry]
      rw [e3, e3, e4]; simp only [entry]
      rw [e1, clear_entry hr e2 hj]
    have h00 : cleared (entry ((p :: r) :: rows)) n 0 0 = p := by simp only [cleared]; rw [if_neg (by omega)]; rfl
    rw [e, h00, hp] at key
    simp only [chio]
    rw [← ih]
    generalize chio n _ = y at *
    generalize det n _ = z at *
    grind

end KnotCert
