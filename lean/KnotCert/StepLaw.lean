import KnotCert.Det
import KnotCert.Switch
import KnotCert.Rows

/-!
# The step law

Colour a knot diagram like a chessboard and give the white regions the numbers 0, 1, ..., n. `goeritzDet` is the determinant
of the reduced Goeritz matrix, with one row for each region but number 0. Classically, its size is the determinant of the knot.

Put a row of crossings into a diagram, with white regions below and above it, and vary its length and kind. `spot_law`: for a
row of `m` crossings the determinant is `a m + b`, where `m` is negative for crossings of the other kind. If a crossing outside
the row is changed, `a` and `b` become `a'` and `b'`, and **`a b' - a' b` is twice a square, up to sign**. This holds for every
diagram and every crossing, and nothing is assumed.

The rest is arithmetic. It says what this means for an infinite family of sums that all come undone in the same way.
-/

namespace KnotCert

/-! ## The Goeritz matrix -/

/-- The Goeritz form, for whole numbers on the edges. -/
def zform : List Coloured → (Nat → Int) → (Nat → Int) → Int
  | [], _, _ => 0
  | C :: R, x, y => C.sign * ((x C.a - x C.c) * (y C.a - y C.c)) + zform R x y

theorem zform_append (A B : List Coloured) (x y : Nat → Int) : zform (A ++ B) x y = zform A x y + zform B x y := by
  induction A with
  | nil => simp [zform]
  | cons C A ih => simp only [List.cons_append, zform, ih]; grind

theorem zform_symm (A : List Coloured) (x y : Nat → Int) : zform A x y = zform A y x := by
  induction A with
  | nil => rfl
  | cons C A ih => simp only [zform, ih]; grind

theorem zform_congr {A : List Coloured} {x x' y y' : Nat → Int} (hx : ∀ C ∈ A, x C.a = x' C.a ∧ x C.c = x' C.c)
    (hy : ∀ C ∈ A, y C.a = y' C.a ∧ y C.c = y' C.c) : zform A x y = zform A x' y' := by
  induction A with
  | nil => rfl
  | cons C A ih =>
    simp only [zform]
    rw [ih (fun D hD => hx D (by simp [hD])) fun D hD => hy D (by simp [hD]), (hx C (by simp)).1, (hx C (by simp)).2,
      (hy C (by simp)).1, (hy C (by simp)).2]

/-- The region with number `i + 1`: 1 on the edges beside it and 0 on the others. `f` gives each edge the number of the
white region beside it. -/
def region (f : Nat → Nat) (i : Nat) : Nat → Int := fun e => if f e = i + 1 then 1 else 0

/-- `f` numbers the white regions of `A` with 0, ..., `n`: edges beside the same white corner have the same number, every number is
used, and two edges with the same number are on one region. -/
structure Regions (A : List Coloured) (f : Nat → Nat) (n : Nat) : Prop where
  flat : ∀ C ∈ A, if C.white then f C.a = f C.b ∧ f C.c = f C.d else f C.b = f C.c ∧ f C.d = f C.a
  used : ∀ i ≤ n, ∃ C ∈ A, f C.a = i ∨ f C.c = i
  small : ∀ C ∈ A, f C.a ≤ n ∧ f C.c ≤ n
  apart : ∀ g : Nat → Nat,
    (∀ C ∈ A, if C.white then g C.a = g C.b ∧ g C.c = g C.d else g C.b = g C.c ∧ g C.d = g C.a) →
    ∀ C ∈ A, ∀ D ∈ A, ∀ x ∈ [C.a, C.c], ∀ y ∈ [D.a, D.c], f x = f y → g x = g y

def reduced (A : List Coloured) (f : Nat → Nat) : Matrix := fun i j => zform A (region f i) (region f j)

/-- The determinant of the reduced Goeritz matrix. -/
def goeritzDet (A : List Coloured) (f : Nat → Nat) (n : Nat) : Int := det n (reduced A f)

/-- The difference between the two white regions at a crossing. -/
def Coloured.rise (C : Coloured) (f : Nat → Nat) : Nat → Int := fun i => region f i C.a - region f i C.c

theorem sign_switch (C : Coloured) : C.switch.sign = -C.sign := by
  rcases C with ⟨a, b, c, d, u, w, o, p⟩
  cases w <;> cases u <;> rfl

theorem reduced_switch (X Y : List Coloured) (C : Coloured) (f : Nat → Nat) :
    reduced (X ++ C.switch :: Y) f = bump (reduced (X ++ C :: Y) f) (-2 * C.sign) (C.rise f) := by
  funext i j
  simp only [reduced, bump, zform_append, zform, sign_switch, Coloured.rise]
  simp only [Coloured.switch]; grind

/-! ## Rows -/

/-- A row whose regions below and above are white: the strands of its crossings are read from `u`. -/
def rowSize (u : Bool) (ls : List (Nat × Nat)) : Int := if u then (ls.length + 1 : Nat) else -((ls.length + 1 : Nat) : Int)

/-- `f` gives the lower edges of the row the number `f l`, and the upper edges the number `f h`. -/
def Along (f : Nat → Nat) (l h r t : Nat) (ls : List (Nat × Nat)) : Prop :=
  f r = f l ∧ f t = f h ∧ ∀ p ∈ ls, f p.1 = f l ∧ f p.2 = f h

theorem zform_row {f : Nat → Nat} {u : Bool} {r t : Nat} (i j : Nat) : ∀ {ls : List (Nat × Nat)} {l h : Nat} {bs : List (Bool × Bool × Bool)},
    bs.length = ls.length + 1 → (∀ b ∈ bs, b.1 = u) → Along f l h r t ls →
    zform (paint (row u l h r t ls) bs) (region f i) (region f j) =
      rowSize u ls * ((region f i l - region f i h) * (region f j l - region f j h))
  | [], l, h, [(w, o, p)], _, hb, ⟨h1, h2, _⟩ => by
    have : w = u := hb (w, o, p) (by simp)
    subst this
    cases w <;> simp [row, col, paint, zform, Coloured.sign, rowSize, region, h1, h2]
  | [], _, _, [], hl, _, _ => by simp at hl
  | [], _, _, _ :: _ :: _, hl, _, _ => by simp at hl
  | _ :: _, _, _, [], hl, _, _ => by simp at hl
  | (a, b) :: ls, l, h, (w, o, p) :: bs, hl, hb, ⟨h1, h2, h3⟩ => by
    have : w = u := hb (w, o, p) (by simp)
    subst this
    have ha : f a = f l := (h3 (a, b) (by simp)).1
    have hb' : f b = f h := (h3 (a, b) (by simp)).2
    have ih := zform_row (f := f) (u := w) (r := r) (t := t) i j (ls := ls) (l := a) (h := b) (bs := bs) (by simpa using hl)
      (fun b hb' => hb b (by simp [hb'])) ⟨h1.trans ha.symm, h2.trans hb'.symm, fun p hp => by
        have := h3 p (by simp [hp]); exact ⟨this.1.trans ha.symm, this.2.trans hb'.symm⟩⟩
    have e : ∀ i, region f i a = region f i l ∧ region f i b = region f i h := fun i => by simp [region, ha, hb']
    have s : rowSize w ((a, b) :: ls) = rowSize w ls + rowSize w [] := by
      cases w <;> simp only [rowSize, List.length_cons, List.length_nil] <;> simp <;> omega
    rw [s]
    cases w <;> simp only [row, col, paint, zform, if_true, Bool.false_eq_true, if_false] at ih ⊢ <;>
      rw [ih, (e i).1, (e i).2, (e j).1, (e j).2] <;> simp [Coloured.sign, rowSize] <;> grind

/-- The determinant of a diagram with a row in it, from the diagram `A` around the row. -/
theorem det_with_row {A : List Coloured} {f g : Nat → Nat} {u : Bool} {l h r t : Nat} {ls : List (Nat × Nat)}
    {bs : List (Bool × Bool × Bool)} (n : Nat) (hl : bs.length = ls.length + 1) (hb : ∀ b ∈ bs, b.1 = u) (hg : Along g l h r t ls)
    (same : ∀ C ∈ A, g C.a = f C.a ∧ g C.c = f C.c) (hl' : g l = f l) (hh' : g h = f h) :
    goeritzDet (A ++ paint (row u l h r t ls) bs) g n =
      climb n (reduced A f) (fun i => region f i l - region f i h) * rowSize u ls + goeritzDet A f n := by
  have e : reduced (A ++ paint (row u l h r t ls) bs) g =
      bump (reduced A f) (rowSize u ls) fun i => region f i l - region f i h := by
    funext i j
    have c : ∀ i, ∀ C ∈ A, region g i C.a = region f i C.a ∧ region g i C.c = region f i C.c :=
      fun i C hC => by simp only [region, (same C hC).1, (same C hC).2, and_self]
    have e1 : ∀ i, region g i l = region f i l ∧ region g i h = region f i h := fun i => by simp [region, hl', hh']
    simp only [reduced, bump, zform_append, zform_row i j hl hb hg, (e1 _).1, (e1 _).2]
    rw [zform_congr (c i) (c j)]
  rw [goeritzDet, e, det_bump, goeritzDet]; grind

/-! ## The law -/

/-- The determinant of the diagram `A` around a row, as a function `a m + b` of the size of the row: `Line A f n l h a b`. -/
def Line (A : List Coloured) (f : Nat → Nat) (n l h : Nat) (a b : Int) : Prop :=
  ∀ (g : Nat → Nat) (u : Bool) (r t : Nat) (ls : List (Nat × Nat)) (bs : List (Bool × Bool × Bool)),
    bs.length = ls.length + 1 → (∀ x ∈ bs, x.1 = u) → Along g l h r t ls →
    (∀ C ∈ A, g C.a = f C.a ∧ g C.c = f C.c) → g l = f l → g h = f h →
    goeritzDet (A ++ paint (row u l h r t ls) bs) g n = a * rowSize u ls + b

/-- **The step law.** The crossing `C` of the diagram around the row is changed. Then the determinants `a m + b` before
and `a' m + b'` after satisfy `a b' - a' b = 2 g²` or `-2 g²`, for a whole number `g`. -/
theorem spot_law (X Y : List Coloured) (C : Coloured) (f : Nat → Nat) (n l h : Nat) :
    ∃ a b a' b' g : Int, Line (X ++ C :: Y) f n l h a b ∧ Line (X ++ C.switch :: Y) f n l h a' b' ∧
      a * b' - a' * b = -2 * C.sign * (g * g) := by
  obtain ⟨g, hg⟩ := step_law (n := n) (G := reduced (X ++ C :: Y) f) (fun i _ j _ => zform_symm _ _ _) (-2 * C.sign)
    (C.rise f) fun i => region f i l - region f i h
  rw [← reduced_switch] at hg
  exact ⟨_, _, _, _, g, fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => det_with_row n h1 h2 h3 h4 h5 h6,
    fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => det_with_row n h1 h2 h3 h4 h5 h6, hg⟩

/-! ## What it means for families

A stage of a route has determinants `a m + b`. The numbers of a stage may change sign when the diagram is redrawn, so only sizes matter. -/

/-- One crossing change between two stages. -/
def Squared (a b a' b' : Int) : Prop := ∃ g : Int, a * b' - a' * b = 2 * (g * g) ∨ a * b' - a' * b = -2 * (g * g)

theorem spot_squared {X Y : List Coloured} {C : Coloured} {f : Nat → Nat} {n l h : Nat} :
    ∃ a b a' b', Line (X ++ C :: Y) f n l h a b ∧ Line (X ++ C.switch :: Y) f n l h a' b' ∧ Squared a b a' b' := by
  obtain ⟨a, b, a', b', g, h1, h2, h3⟩ := spot_law X Y C f n l h
  refine ⟨a, b, a', b', h1, h2, g, ?_⟩
  rcases C with ⟨_, _, _, _, u, w, _, _⟩
  cases u <;> cases w <;> simp [Coloured.sign] at h3 <;> omega

/-- If the next stage has determinant 1 for every row, or for three rows in a row, then `a` is twice a square. -/
theorem Squared.last {a b a' b' : Int} (h : Squared a b a' b') {m : Int}
    (h0 : a' * m + b' = 1 ∨ a' * m + b' = -1) (h1 : a' * (m + 1) + b' = 1 ∨ a' * (m + 1) + b' = -1)
    (h2 : a' * (m + 2) + b' = 1 ∨ a' * (m + 2) + b' = -1) : ∃ g : Int, a = 2 * (g * g) ∨ a = -2 * (g * g) := by
  have e1 : a' * (m + 1) = a' * m + a' := by grind
  have e2 : a' * (m + 2) = a' * m + 2 * a' := by grind
  have ha : a' = 0 := by omega
  subst ha
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  have hb : b' = 1 ∨ b' = -1 := by omega
  rcases hb with rfl | rfl <;> omega

/-- On the shared route of 9_13 # 7_7 and 9_13 # 8_13, the knot before the last change has determinant `|160 m + 143|` for a row of `m` crossings
(computed, docs/step-law.md). No one crossing change outside the row can bring all of them to determinant 1. -/
theorem no_last_step (b b' : Int) (hb : b' = 1 ∨ b' = -1) : ¬ Squared 160 b 0 b' := by
  rintro ⟨g, hg⟩
  have h : g * g = 80 ∨ g * g = -80 := by rcases hb with rfl | rfl <;> omega
  have key : ∀ k : Int, 0 ≤ k → k * k ≠ 80 ∧ k * k ≠ -80 := fun k hk => by
    by_cases h8 : k ≤ 8
    · have : k * k ≤ 8 * 8 := Int.mul_le_mul h8 h8 hk (by omega)
      have := Int.mul_nonneg hk hk
      omega
    · have : 9 * 9 ≤ k * k := Int.mul_le_mul (by omega) (by omega) (by omega) hk
      omega
  rcases Int.le_total 0 g with h0 | h0
  · have := key g h0; omega
  · have := key (-g) (by omega); simp only [Int.neg_mul_neg] at this; omega

/-- **Two changes before the end.** If a stage `a m + b` reaches one with `a' = 2 g²` in one change, then every odd number `p` that divides `a`
divides `g² b + k²` or `g² b - k²` for some `k`: up to sign, `b` is a square modulo `p`, unless `p` shares a factor with `g`. -/
theorem Squared.before_last {a b b' g p : Int} (h : Squared a b (2 * (g * g)) b') (hp : p % 2 = 1) (hd : p ∣ a) :
    ∃ k : Int, p ∣ g * g * b + k * k ∨ p ∣ g * g * b - k * k := by
  obtain ⟨c, rfl⟩ := hd
  obtain ⟨k, hk⟩ := h
  obtain ⟨q, hq⟩ : ∃ q, p = 2 * q + 1 := ⟨p / 2, by omega⟩
  have half : ∀ {x : Int}, p ∣ 2 * x → p ∣ x := fun {x} ⟨y, hy⟩ => ⟨x - q * y, by subst hq; grind⟩
  refine ⟨k, ?_⟩
  rcases hk with hk | hk
  · exact .inl (half ⟨c * b', by grind⟩)
  · exact .inr (half ⟨c * b', by grind⟩)

/-- **The first change.** Take the sum of K(s) and N(r + x) with s = a/g, r = b/m and x = A/C, and undo the clasp of
docs/families.md. The determinants of the sum and of the knot after the change are the numerators of `g (r + x)` and of
`1/(1/2 + s) + r + x`. If x runs through a family, `(A, C)` and `(A', C')` are its two coefficients, with `A C' - A' C = ±1`, and
the square in the law is always that of `g m`. -/
theorem clasp_step (g m b h A C A' C' : Int) :
    (g * (b * C + m * A)) * (2 * g * m * C' + h * (b * C' + m * A')) -
      (g * (b * C' + m * A')) * (2 * g * m * C + h * (b * C + m * A)) =
      2 * (g * m * (g * m)) * (A * C' - A' * C) := by grind

/-- The fixed knot stays visible: if `f` divides both numbers of the sum, it divides twice the square of the first step. -/
theorem fixed_divides {f a b a' b' g : Int} (h : a * b' - a' * b = 2 * (g * g)) (ha : f ∣ a) (hb : f ∣ b) : f ∣ 2 * (g * g) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x * b' - a' * y, by rw [← h]; grind⟩

end KnotCert
