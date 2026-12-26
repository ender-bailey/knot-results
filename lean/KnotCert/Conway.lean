import KnotCert.Chain
import KnotCert.Lowers
import KnotCert.Lower

/-!
# Two-bridge knots with one row of any length

`conway [a, b, c, ...]` is the two-bridge knot or link with fraction `a + 1/(b + 1/(c + ...))` in
its standard diagram: rows of `a`, `b`, `c`, ... crossings, in turn side by side and on top of
one another. It is SnapPy's `RationalTangle(p, q).numerator_closure()`, including the mirror image.
-/

namespace KnotCert

/-- A diagram with four loose ends, and a label that is still free. -/
structure Tangle where
  crossings : Diagram
  sw : Nat
  se : Nat
  ne : Nat
  nw : Nat
  next : Nat

/-- Twist the two right ends (or, if not `side`, the two lower ends) `k` times. -/
def Tangle.twist (side u : Bool) : Nat → Tangle → Tangle
  | 0, T => T
  | k + 1, ⟨R, sw, se, ne, nw, n⟩ =>
    if side then Tangle.twist side u k ⟨R ++ [col u se n (n + 1) ne], sw, n, n + 1, nw, n + 2⟩
    else Tangle.twist side u k ⟨R ++ [col u n (n + 1) se sw], n, n + 1, ne, nw, n + 2⟩

/-- The rational tangle, built from the last entry to the first. -/
def tangle : List Int → Bool → Tangle
  | [], true => ⟨[], 1, 2, 2, 1, 3⟩
  | [], false => ⟨[], 1, 1, 2, 2, 3⟩
  | b :: bs, side => (tangle bs (!side)).twist side (0 < b) b.natAbs

/-- All but the first row, as a template with a gap for that row. -/
def gap (bs : List Int) : Temp :=
  let T := tangle bs false
  ⟨T.crossings, T.se, T.ne, T.sw, T.nw⟩

/-- Names for the edges inside a row of `k + 1` crossings. -/
def between (M : Nat) : Nat → List Pair
  | 0 => []
  | k + 1 => (M, M + 1) :: between (M + 2) k

/-- Close the gap without crossings. (The names on the right are kept, because `connectedSum` cuts
the edge with name 1, and that is where it can be.) -/
def Temp.close (T : Temp) : Diagram :=
  mapLabels (fun x => if x = T.l then T.r else if x = T.h then T.t else x) T.rest

/-- A template with a row of `|a|` crossings, whose kind is the sign of `a`. -/
def Temp.put (T : Temp) (M : Nat) (a : Int) : Diagram :=
  if a = 0 then T.close else T.fill (0 < a) (between M (a.natAbs - 1))

def conway : List Int → Diagram
  | [] => []
  | a :: bs => (gap bs).put (tangle bs false).next a

/-- Numerator and denominator of `a + 1/(b + 1/(c + ...))`. -/
def fraction : List Int → Int × Int
  | [] => (1, 0)
  | a :: bs => (a * (fraction bs).1 + (fraction bs).2, (fraction bs).1)

theorem between_low {M : Nat} : ∀ {k : Nat} {x : Nat}, x ∈ flat (between M k) → M ≤ x
  | 0, x, h => by simp [between, flat] at h
  | k + 1, x, h => by
    rw [between, flat_cons] at h
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | h
    · omega
    · omega
    · have := between_low h; omega

theorem between_new : ∀ (k M : Nat), NewPairs M (between M k)
  | 0, M => ⟨List.nodup_nil, by simp [between, flat]⟩
  | k + 1, M => by
    refine ⟨?_, fun x hx => between_low hx⟩
    rw [between, flat_cons]
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, (between_new k (M + 2)).1⟩⟩
    · rcases List.mem_cons.mp h with h | h
      · simp at h
      · have := between_low h; omega
    · have := between_low h; simp only at this; omega

theorem between_length (M : Nat) : ∀ k, (between M k).length = k
  | 0 => rfl
  | k + 1 => by rw [between, List.length_cons, between_length (M + 2) k]

theorem NewPairs.mono {M M' : Nat} {ls : List Pair} (h : NewPairs M ls) (hM : M' ≤ M) : NewPairs M' ls :=
  ⟨h.1, fun x hx => Nat.le_trans hM (h.2 x hx)⟩

/-! ## Sums with one of these knots -/

def shiftBy (s : Nat) (x : Nat) : Nat := x + s

theorem replaceFirst_left {old new : Nat} (Z : Diagram) : ∀ {R : Diagram}, old ∈ labels R →
    replaceFirst old new (R ++ Z) = replaceFirst old new R ++ Z
  | [], h => by simp [labels] at h
  | (a, b, c, d) :: R, h => by
    simp only [List.cons_append, replaceFirst]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · next h1 h2 h3 h4 =>
            simp only [beq_iff_eq] at h1 h2 h3 h4
            simp only [labels_cons, List.mem_cons] at h
            have : old ∈ labels R := by
              rcases h with h | h | h | h | h
              · exact absurd h.symm h1
              · exact absurd h.symm h2
              · exact absurd h.symm h3
              · exact absurd h.symm h4
              · exact h
            rw [replaceFirst_left Z this]; rfl

/-- The template for the sum of `d` with the knots that fill the gap of `T`. -/
def Temp.sum (d : Diagram) (T : Temp) : Temp :=
  let s := (labels d).foldl max 0
  ⟨replaceFirst 1 (1 + s) d ++ replaceFirst (1 + s) 1 (mapLabels (· + s) T.rest), T.l + s, T.h + s, T.r + s, T.t + s⟩

theorem Temp.sum_fill (d : Diagram) (T : Temp) (u : Bool) (ls : List Pair) (h : 1 ∈ labels T.rest) :
    connectedSum d (T.fill u ls) = (T.sum d).fill u (ls.map (onPair (· + (labels d).foldl max 0))) := by
  have h1 : 1 + (labels d).foldl max 0 ∈ labels (mapLabels (· + (labels d).foldl max 0) T.rest) := by
    rw [labels_map]; exact List.mem_map_of_mem h
  show replaceFirst 1 _ d ++ replaceFirst _ 1 (mapLabels (· + (labels d).foldl max 0) (T.fill u ls)) = _
  rw [Temp.map_fill, replaceFirst_left _ h1]
  simp only [Temp.fill, Temp.sum, List.append_assoc]

theorem shift_new {M s : Nat} {ls : List Pair} (h : NewPairs M ls) : NewPairs M (ls.map (onPair (· + s))) := by
  constructor
  · rw [flat_map]
    exact List.pairwise_map.mpr (h.1.imp fun hne he => hne (by simpa using he))
  · intro x hx; rw [flat_map] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := h.2 y hy; omega

end KnotCert
