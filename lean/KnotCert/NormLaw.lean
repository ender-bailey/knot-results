import KnotCert.Det

/-!
# The step law for Alexander polynomials

Let `V` be a Seifert matrix. The Alexander polynomial is the determinant of `x V - y Vᵀ`, with `x = t` and `y = 1`, up to a
power of `t`. We keep both variables, so that `t ↦ 1/t` becomes the swap of `x` and `y`.

Take two discs that do not meet, each crossed by the knot twice in opposite directions. `k` full twists along the first add `k v vᵀ`
to `V`, and a crossing change, one full twist along the second, adds `e u uᵀ` with `e = 1` or `-1`. This is classical and not in Lean.
What is proved here is what follows for the determinants:

* `norm_law`: they are `A k + B` before the change and `A' k + B'` after it, and
  **`A B' - A' B = -e (x - y)² g(x, y) g(y, x)`** for a polynomial `g` with whole coefficients.
* `sign_rule`: at `t = -1` this is a square with the sign of the crossing.
* `norm_law_last`: before the last change of a route, `A` itself has this form.
-/

namespace KnotCert

/-! ## Determinants: columns, transposes and rank one -/

/-- Leave out row `i` and the first column. -/
def side_minor (M : Matrix) (i : Nat) : Matrix := fun r c => M (skip i r) (c + 1)

/-- Expansion along the first column. -/
theorem det_column : ∀ (n : Nat) (M : Matrix),
    det (n + 1) M = sumTo (n + 1) fun i => alt i * (M i 0 * det n (side_minor M i))
  | 0, M => by simp [det, sumTo]
  | n + 1, M => by
    rw [det, sumTo_front, sumTo_front (n + 1) fun i => alt i * (M i 0 * det (n + 1) (side_minor M i))]
    have e0 : minor M 0 = side_minor M 0 := by funext i j; simp [minor, side_minor, skip]
    have e1 : sumTo (n + 1) (fun j => alt (j + 1) * (M 0 (j + 1) * det (n + 1) (minor M (j + 1)))) =
        sumTo (n + 1) fun j => sumTo (n + 1) fun i =>
          -(alt j * alt i) * (M 0 (j + 1) * M (i + 1) 0 * det n (side_minor (minor M (j + 1)) i)) :=
      sumTo_congr fun j _ => by
        rw [det_column n, ← sumTo_mul, ← sumTo_mul]
        refine sumTo_congr fun i _ => ?_
        have : minor M (j + 1) i 0 = M (i + 1) 0 := by simp [minor, skip]
        rw [this]; simp only [alt]; grind
    have e2 : sumTo (n + 1) (fun i => alt (i + 1) * (M (i + 1) 0 * det (n + 1) (side_minor M (i + 1)))) =
        sumTo (n + 1) fun i => sumTo (n + 1) fun j =>
          -(alt j * alt i) * (M 0 (j + 1) * M (i + 1) 0 * det n (side_minor (minor M (j + 1)) i)) :=
      sumTo_congr fun i _ => by
        rw [det, ← sumTo_mul, ← sumTo_mul]
        refine sumTo_congr fun j _ => ?_
        have h1 : side_minor M (i + 1) 0 j = M 0 (j + 1) := by simp [side_minor, skip]
        have h2 : minor (side_minor M (i + 1)) j = side_minor (minor M (j + 1)) i := by
          funext r c
          have a : skip (i + 1) (r + 1) = skip i r + 1 := by simp only [skip]; repeat' split
                                                             all_goals omega
          have b : skip (j + 1) (c + 1) = skip j c + 1 := by simp only [skip]; repeat' split
                                                             all_goals omega
          simp only [minor, side_minor, a, b]
        rw [h1, h2]; simp only [alt]; grind
    rw [e0, e1, e2, sumTo_swap]

def turned (M : Matrix) : Matrix := fun i j => M j i

theorem det_turned : ∀ (n : Nat) (M : Matrix), det n (turned M) = det n M
  | 0, _ => rfl
  | n + 1, M => by
    rw [det_column n M, det]
    refine sumTo_congr fun j _ => ?_
    have : minor (turned M) j = turned (side_minor M j) := rfl
    rw [this, det_turned n]; rfl

/-- `M` with `c p qᵀ` added. -/
def push (M : Matrix) (c : Int) (p q : Nat → Int) : Matrix := fun i j => M i j + c * (p i * q j)

/-- `p` and `q` paired by the cofactors of `M`. -/
def pair (n : Nat) (M : Matrix) (p q : Nat → Int) : Int := sumTo n fun r => p r * det n (withRow M r q)

/-- Rows above `m` have the multiple of `q` already. -/
def partly (M : Matrix) (c : Int) (p q : Nat → Int) (m : Nat) : Matrix := fun i j => if i < m then M i j + c * (p i * q j) else M i j

theorem partly_row {n : Nat} (M : Matrix) (c : Int) (p q : Nat → Int) {m : Nat} (hm : m < n) : ∀ k ≤ n,
    det n (withRow (partly M c p q k) m q) = det n (withRow M m q)
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := partly_row M c p q hm k (by omega)
    by_cases hne : k = m
    · subst hne
      rw [← ih]; congr 1; funext i j; simp only [partly, withRow]
      by_cases h : i = k
      · simp [h]
      · simp only [h, if_false]
        by_cases h3 : i < k
        · rw [if_pos (by omega), if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · have e : withRow (partly M c p q (k + 1)) m q =
          withRow (withRow (partly M c p q k) m q) k fun j => withRow (partly M c p q k) m q k j + (c * p k) * q j := by
        funext i j; simp only [partly, withRow]
        by_cases h1 : i = m
        · subst h1; simp [Ne.symm hne]
        · by_cases h2 : i = k
          · subst h2; simp [h1]; grind
          · simp only [h1, h2, if_false]
            by_cases h3 : i < k
            · rw [if_pos (by omega), if_pos h3]
            · rw [if_neg (by omega), if_neg h3]
      rw [e, det_row (by omega), withRow_self, ih]
      have h0 : det n (withRow (withRow (partly M c p q k) m q) k q) = 0 :=
        det_repeat (r := k) (s := m) (by omega) hm hne fun j _ => by simp [withRow, Ne.symm hne]
      rw [h0]; simp

theorem push_row {n : Nat} (M : Matrix) (c : Int) (p q : Nat → Int) {m : Nat} (hm : m < n) :
    det n (withRow (push M c p q) m q) = det n (withRow M m q) := by
  rw [← partly_row M c p q hm n (Nat.le_refl _)]
  exact det_congr fun i hi j _ => by simp [withRow, partly, push, hi]

theorem det_push (n : Nat) (M : Matrix) (c : Int) (p q : Nat → Int) :
    det n (push M c p q) = det n M + c * pair n M p q := by
  have main : ∀ m ≤ n, det n (partly M c p q m) = det n M + c * sumTo m fun r => p r * det n (withRow M r q) := by
    intro m
    induction m with
    | zero => intro _; simp only [sumTo, Int.mul_zero, Int.add_zero]; exact det_congr fun i _ j _ => by simp [partly]
    | succ m ih =>
      intro hm
      have e : partly M c p q (m + 1) = withRow (partly M c p q m) m fun j => partly M c p q m m j + (c * p m) * q j := by
        funext i j; simp only [partly, withRow]
        by_cases h2 : i = m
        · subst h2; simp; grind
        · simp only [h2, if_false]
          by_cases h3 : i < m
          · rw [if_pos (by omega), if_pos h3]
          · rw [if_neg (by omega), if_neg h3]
      rw [e, det_row (by omega), withRow_self, ih (by omega), partly_row M c p q (by omega) m (by omega)]
      simp only [sumTo]; grind
  rw [pair, ← main n (Nat.le_refl _)]
  exact det_congr fun i hi j _ => by simp [partly, push, hi]

theorem pair_turned (n : Nat) (M : Matrix) (p q : Nat → Int) : pair n (turned M) q p = pair n M p q := by
  have h1 := det_push n M 1 p q
  have h2 := det_push n (turned M) 1 q p
  have e : push (turned M) 1 q p = turned (push M 1 p q) := by funext i j; simp only [push, turned]; grind
  rw [e, det_turned, det_turned] at h2
  omega

theorem det_exchange {n r s : Nat} (hr : r < n) (hs : s < n) (h : r ≠ s) (M : Matrix) (p q : Nat → Int) :
    det n (withRow (withRow M r p) s q) = -det n (withRow (withRow M r q) s p) := by
  have same : ∀ v, det n (withRow (withRow M r v) s v) = 0 := fun v =>
    det_repeat hr hs h fun j _ => by simp [withRow, h]
  have h1 := same fun j => p j + 1 * q j
  rw [det_row hs, withRow_comm _ h, det_row hr, withRow_comm _ h _ q, det_row hr] at h1
  rw [← withRow_comm _ h, ← withRow_comm _ h, ← withRow_comm _ h, ← withRow_comm _ h, same, same] at h1
  grind

/-- Every row is a relation: the cofactors of `q` combine the rows of `M` to `det M · q`. -/
theorem rows_solve (n : Nat) (M : Matrix) (q : Nat → Int) (j : Nat) (hj : j < n) :
    sumTo n (fun i => det n (withRow M i q) * M i j) = det n M * q j := by
  -- pair the column `j` of `M` with `q`: this adds to column `j` of the transposed matrix a multiple of itself
  have h : pair n M (fun i => M i j) q = pair n (turned M) q fun i => M i j := (pair_turned n M _ q).symm
  have e : pair n (turned M) q (fun i => M i j) = q j * det n M := by
    have each : ∀ r < n, det n (withRow (turned M) r fun i => M i j) = if r = j then det n M else 0 := fun r hr => by
      by_cases hrj : r = j
      · subst hrj
        have : withRow (turned M) r (fun i => M i r) = turned M := withRow_self (turned M) r
        rw [this, det_turned, if_pos rfl]
      · rw [if_neg hrj]
        exact det_repeat (r := r) (s := j) hr hj hrj fun k _ => by simp [withRow, turned, Ne.symm hrj]
    have pick : ∀ m, sumTo m (fun r => q r * if r = j then det n M else 0) = if j < m then q j * det n M else 0 := by
      intro m
      induction m with
      | zero => simp [sumTo]
      | succ m ih =>
        simp only [sumTo, ih]
        by_cases h1 : m = j
        · subst h1; simp
        · by_cases h2 : j < m
          · rw [if_pos h2, if_neg h1, if_pos (by omega)]; simp
          · rw [if_neg h2, if_neg h1, if_neg (by omega)]; simp
    rw [pair, sumTo_congr fun r hr => by rw [each r hr], pick, if_pos hj]
  rw [e, pair] at h
  rw [show det n M * q j = q j * det n M by grind, ← h]
  exact sumTo_congr fun i _ => by grind

/-- Two rows replaced; 0 if they are the same row. -/
def two (n : Nat) (M : Matrix) (r s : Nat) (p q : Nat → Int) : Int :=
  if r = s then 0 else det n (withRow (withRow M r p) s q)

/-- Jacobi's identity for two rows. -/
theorem jacobi {n r s : Nat} (hr : r < n) (hs : s < n) (M : Matrix) (p q : Nat → Int) :
    det n (withRow M r p) * det n (withRow M s q) - det n (withRow M s p) * det n (withRow M r q) =
      det n M * two n M r s p q := by
  by_cases h : r = s
  · subst h; simp [two]
  rw [two, if_neg h]
  let N := withRow M r p
  -- row `s` of `N` becomes the combination of the rows of `M` that gives `det M · q`
  have key : ∀ m ≤ n, det n (withRow N s fun j => sumTo m fun i => det n (withRow M i q) * M i j) =
      (if s < m then det n (withRow M s q) * det n N else 0) +
      (if r < m then -(det n (withRow M r q) * det n (withRow M s p)) else 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      have := det_scale hs N 0 fun _ => 0
      simp at this; simpa [sumTo] using this
    | succ m ih =>
      intro hm
      simp only [sumTo]
      rw [show (fun j => sumTo m (fun i => det n (withRow M i q) * M i j) + det n (withRow M m q) * M m j) =
        fun j => (fun j => sumTo m (fun i => det n (withRow M i q) * M i j)) j + det n (withRow M m q) * (M m) j from rfl,
        det_row hs, ih (by omega)]
      by_cases h1 : m = s
      · subst h1
        have e : withRow N m (M m) = N := by
          funext i j; simp only [N, withRow]
          by_cases h2 : i = m
          · subst h2; simp [Ne.symm h]
          · simp [h2]
        rw [e]
        by_cases h3 : r < m
        · rw [if_neg (by omega), if_pos h3, if_pos (by omega), if_pos (by omega)]; grind
        · rw [if_neg (by omega), if_neg h3, if_pos (by omega), if_neg (by omega)]; grind
      · by_cases h2 : m = r
        · subst h2
          have e : det n (withRow N s (M m)) = -det n (withRow M s p) := by
            rw [det_exchange hr hs h, withRow_self]
          rw [e]
          by_cases h3 : s < m
          · rw [if_pos h3, if_neg (by omega), if_pos (by omega), if_pos (by omega)]; grind
          · rw [if_neg h3, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; grind
        · have e : det n (withRow N s (M m)) = 0 :=
            det_repeat (r := s) (s := m) hs (by omega) (Ne.symm h1) fun j _ => by simp [N, withRow, h1, h2]
          rw [e]
          have a1 : (s < m + 1) = (s < m) := by apply propext; omega
          have a2 : (r < m + 1) = (r < m) := by apply propext; omega
          simp only [a1, a2]; grind
  have k := key n (Nat.le_refl _)
  rw [if_pos hs, if_pos hr] at k
  have e : det n (withRow N s fun j => sumTo n fun i => det n (withRow M i q) * M i j) = det n M * det n (withRow N s q) := by
    rw [← det_scale hs]
    exact det_congr fun i _ j hj => by
      simp only [withRow]; split
      · exact rows_solve n M q j hj
      · rfl
  rw [e] at k
  show _ = det n M * det n (withRow N s q)
  rw [k]; show _ = _ * det n (withRow M r p) + _; grind

theorem sumTo_prod (n : Nat) (f g : Nat → Int) : sumTo n f * sumTo n g = sumTo n fun r => sumTo n fun s => f r * g s := by
  rw [show sumTo n f * sumTo n g = sumTo n g * sumTo n f by grind, ← sumTo_mul]
  exact sumTo_congr fun r _ => by rw [sumTo_mul]; grind

/-- How the pairing of `v` with itself changes when `c u uᵀ` is added. -/
theorem pair_push (n : Nat) (M : Matrix) (c : Int) (u v : Nat → Int) :
    pair n (push M c u u) v v = pair n M v v + c * sumTo n fun s => sumTo n fun r => v s * (u r * two n M s r v u) := by
  rw [← sumTo_mul]
  simp only [pair]
  rw [← sumTo_add]
  refine sumTo_congr fun s hs => ?_
  let N := withRow M s v
  have h1 := det_push n N c u u
  have h2 : det n (push N c u u) = det n (withRow (push M c u u) s v) + (c * u s) * det n (withRow M s u) := by
    rw [← push_row M c u u hs, ← det_row hs]
    refine det_congr fun i _ j _ => ?_
    simp only [push, N, withRow]; split
    · next h => subst h; grind
    · rfl
  have h3 : pair n N u u = u s * det n (withRow M s u) + sumTo n fun r => u r * two n M s r v u := by
    have split : ∀ m, sumTo m (fun r => u r * det n (withRow N r u)) =
        (if s < m then u s * det n (withRow M s u) else 0) + sumTo m fun r => u r * two n M s r v u := by
      intro m
      induction m with
      | zero => simp [sumTo]
      | succ m ih =>
        simp only [sumTo, ih]
        by_cases h : s = m
        · subst h
          have : withRow N s u = withRow M s u := withRow_twice M s v u
          simp only [this, two]; rw [if_neg (by omega), if_pos (by omega)]; simp; grind
        · have a : (s < m + 1) = (s < m) := by apply propext; omega
          simp only [two, h, a, if_false]; grind
    have := split n
    rw [if_pos hs] at this; exact this
  rw [h3, h2] at h1
  have : sumTo n (fun r => v s * (u r * two n M s r v u)) = v s * sumTo n fun r => u r * two n M s r v u := sumTo_mul _ _ _
  rw [this]
  show v s * det n (withRow (push M c u u) s v) = v s * det n N + _
  have : det n (withRow (push M c u u) s v) = det n N + c * sumTo n fun r => u r * two n M s r v u := by grind
  rw [this]; grind

/-- **The law for all square matrices**, symmetric or not. -/
theorem pair_law (n : Nat) (M : Matrix) (c : Int) (u v : Nat → Int) :
    pair n M v v * det n (push M c u u) - pair n (push M c u u) v v * det n M = c * (pair n M u v * pair n M v u) := by
  have hj : pair n M v v * pair n M u u - pair n M u v * pair n M v u =
      det n M * sumTo n fun s => sumTo n fun r => v s * (u r * two n M s r v u) := by
    have e : pair n M u v * pair n M v u = pair n M v u * pair n M u v := by grind
    rw [e]
    simp only [pair]
    rw [sumTo_prod, sumTo_prod, ← sumTo_mul]
    rw [show ∀ a b : Int, a - b = a + -1 * b by intros; grind, ← sumTo_mul, ← sumTo_add]
    refine sumTo_congr fun s hs => ?_
    rw [← sumTo_mul, ← sumTo_mul, ← sumTo_add]
    refine sumTo_congr fun r hr => ?_
    have := jacobi hs hr M v u
    grind
  rw [pair_push, det_push]; grind

/-! ## Homogeneous polynomials in two variables -/

/-- The value at `(x, y)` of the polynomial of degree `d` with coefficients `c`: the sum of `c i · x^i · y^(d - i)`. -/
def binaryForm (d : Nat) (c : Nat → Int) (x y : Int) : Int := sumTo (d + 1) fun i => c i * (x ^ i * y ^ (d - i))

def IsForm (d : Nat) (f : Int → Int → Int) : Prop := ∃ c, ∀ x y, f x y = binaryForm d c x y

theorem IsForm.add {d f g} (hf : IsForm d f) (hg : IsForm d g) : IsForm d fun x y => f x y + g x y := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  refine ⟨fun i => a i + b i, fun x y => ?_⟩
  dsimp only; rw [ha, hb, binaryForm, binaryForm, binaryForm, ← sumTo_add]
  exact sumTo_congr fun i _ => by grind

theorem IsForm.scale {d f} (k : Int) (hf : IsForm d f) : IsForm d fun x y => k * f x y := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun i => k * a i, fun x y => ?_⟩
  dsimp only; rw [ha, binaryForm, binaryForm, ← sumTo_mul]
  exact sumTo_congr fun i _ => by grind

theorem IsForm.zero (d : Nat) : IsForm d fun _ _ => 0 :=
  ⟨fun _ => 0, fun x y => by rw [binaryForm, sumTo_zero]; intros; simp⟩

theorem IsForm.const (k : Int) : IsForm 0 fun _ _ => k := ⟨fun _ => k, fun x y => by simp [binaryForm, sumTo]⟩

theorem IsForm.sum {d n} {f : Nat → Int → Int → Int} (h : ∀ i < n, IsForm d (f i)) : IsForm d fun x y => sumTo n fun i => f i x y := by
  induction n with
  | zero => exact .zero d
  | succ n ih => exact (ih fun i hi => h i (by omega)).add (h n (by omega))

theorem IsForm.timesX {d f} (hf : IsForm d f) : IsForm (d + 1) fun x y => x * f x y := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun i => match i with | 0 => 0 | i + 1 => a i, fun x y => ?_⟩
  dsimp only; rw [ha, binaryForm, binaryForm, sumTo_front (d + 1), ← sumTo_mul]
  simp only [Int.zero_mul, Int.zero_add]
  exact sumTo_congr fun i _ => by rw [Nat.add_sub_add_right, Int.pow_succ]; grind

theorem IsForm.timesY {d f} (hf : IsForm d f) : IsForm (d + 1) fun x y => y * f x y := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun i => if i ≤ d then a i else 0, fun x y => ?_⟩
  dsimp only; rw [ha, binaryForm, binaryForm, ← sumTo_mul]
  simp only [sumTo]
  rw [if_pos (Nat.le_refl d), if_neg (show ¬ d + 1 ≤ d by omega)]
  have e : sumTo d (fun i => y * (a i * (x ^ i * y ^ (d - i)))) =
      sumTo d fun i => (if i ≤ d then a i else 0) * (x ^ i * y ^ (d + 1 - i)) :=
    sumTo_congr fun i hi => by rw [if_pos (by omega), show d + 1 - i = d - i + 1 by omega, Int.pow_succ]; grind
  rw [e, show d + 1 - d = d - d + 1 by omega, Int.pow_succ]; grind

/-- Entries of degree 1 give a determinant of degree `n`. -/
theorem det_isForm : ∀ (n : Nat) (P Q : Matrix), IsForm n fun x y => det n fun i j => x * P i j + y * Q i j
  | 0, _, _ => .const 1
  | n + 1, P, Q => by
    simp only [det]
    refine .sum fun j _ => ?_
    have h := det_isForm n (minor P j) (minor Q j)
    obtain ⟨a, ha⟩ := (h.timesX.scale (alt j * P 0 j)).add (h.timesY.scale (alt j * Q 0 j))
    refine ⟨a, fun x y => ?_⟩
    rw [← ha]; dsimp only
    show alt j * ((x * P 0 j + y * Q 0 j) * det n fun i k => x * minor P j i k + y * minor Q j i k) = _
    grind

/-- One constant row lowers the degree by 1. -/
theorem det_row_isForm : ∀ (n r : Nat) (_ : r < n + 1) (P Q : Matrix) (w : Nat → Int),
    IsForm n fun x y => det (n + 1) (withRow (fun i j => x * P i j + y * Q i j) r w)
  | n, 0, _, P, Q, w => by
    simp only [det]
    refine .sum fun j _ => ?_
    obtain ⟨a, ha⟩ := (det_isForm n (minor P j) (minor Q j)).scale (alt j * w j)
    refine ⟨a, fun x y => ?_⟩
    rw [← ha]; dsimp only
    have : minor (withRow (fun i j => x * P i j + y * Q i j) 0 w) j = fun i k => x * minor P j i k + y * minor Q j i k := by
      funext i k; simp [minor, withRow]
    rw [this]; simp only [withRow, if_true]; grind
  | 0, r + 1, h, _, _, _ => by omega
  | n + 1, r + 1, h, P, Q, w => by
    rw [show (fun x y => det (n + 1 + 1) (withRow (fun i j => x * P i j + y * Q i j) (r + 1) w)) =
      fun x y => sumTo (n + 1 + 1) fun j => alt j * (withRow (fun i j => x * P i j + y * Q i j) (r + 1) w 0 j *
        det (n + 1) (minor (withRow (fun i j => x * P i j + y * Q i j) (r + 1) w) j)) from rfl]
    refine .sum fun j _ => ?_
    have hf := det_row_isForm n r (by omega) (minor P j) (minor Q j) fun k => w (skip j k)
    obtain ⟨a, ha⟩ := (hf.timesX.scale (alt j * P 0 j)).add (hf.timesY.scale (alt j * Q 0 j))
    refine ⟨a, fun x y => ?_⟩
    rw [← ha]; dsimp only; rw [minor_withRow]
    have : withRow (fun i j => x * P i j + y * Q i j) (r + 1) w 0 j = x * P 0 j + y * Q 0 j := by simp [withRow]
    rw [this]
    show alt j * (_ * det (n + 1) (withRow (fun i k => x * minor P j i k + y * minor Q j i k) r fun k => w (skip j k))) = _
    grind

/-! ## Seifert matrices -/

/-- `x V - y Vᵀ`. -/
def pencil (V : Matrix) (x y : Int) : Matrix := fun i j => x * V i j + y * -V j i

/-- The Alexander polynomial in two variables, from a Seifert matrix of size `n`. With `n = 2 h`, the usual symmetric one is
`alexander n V t 1 / t^h`. -/
def alexander (n : Nat) (V : Matrix) (x y : Int) : Int := det n (pencil V x y)

theorem alexander_isForm (n : Nat) (V : Matrix) : IsForm n (alexander n V) := det_isForm n V fun i j => -V j i

theorem pencil_bump (V : Matrix) (c x y : Int) (u : Nat → Int) :
    pencil (bump V c u) x y = push (pencil V x y) (c * (x - y)) u u := by
  funext i j; simp only [pencil, bump, push]; grind

/-- Swapping the variables changes the sign and turns the matrix. -/
theorem pair_swap (n : Nat) (V : Matrix) (u v : Nat → Int) (x y : Int) :
    pair (n + 1) (pencil V x y) v u = (-1) ^ n * pair (n + 1) (pencil V y x) u v := by
  obtain ⟨a, ha⟩ : IsForm n fun x y => pair (n + 1) (pencil V x y) u v :=
    .sum fun r hr => (det_row_isForm n r hr V (fun i j => -V j i) v).scale (u r)
  have e : turned (pencil V x y) = pencil V (-y) (-x) := by funext i j; simp only [turned, pencil]; grind
  rw [← pair_turned, e]
  have h1 := ha (-y) (-x)
  have h2 := ha y x
  simp only at h1 h2
  rw [h1, h2, binaryForm, binaryForm, ← sumTo_mul]
  refine sumTo_congr fun i hi => ?_
  have p : ∀ (z : Int) (k : Nat), (-z) ^ k = (-1) ^ k * z ^ k := fun z k => by
    rw [← Int.mul_pow]; congr 1; omega
  have q : (-1 : Int) ^ n = (-1) ^ i * (-1) ^ (n - i) := by rw [← Int.pow_add]; congr 1; omega
  rw [p y, p x, q]; grind

/-- **The norm law.** `V` is a square matrix of even size `n + 1`, such as a Seifert matrix. `k` full twists in the spot add `k v vᵀ`, and a
crossing change adds `e u uᵀ`. Then the Alexander polynomials are `A k + B` before the change and `A' k + B'` after it, for every `k`, and
`A B' - A' B = -e (x - y)² g(x, y) g(y, x)`, where `g` is a homogeneous polynomial of degree `n` with whole coefficients. -/
theorem norm_law (n : Nat) (hn : n % 2 = 1) (V : Matrix) (e : Int) (u v : Nat → Int) :
    ∃ (A A' : Int → Int → Int) (g : Nat → Int), IsForm (n + 1) A ∧ IsForm (n + 1) A' ∧
      (∀ k x y, alexander (n + 1) (bump V k v) x y = A x y * k + alexander (n + 1) V x y) ∧
      (∀ k x y, alexander (n + 1) (bump (bump V e u) k v) x y = A' x y * k + alexander (n + 1) (bump V e u) x y) ∧
      ∀ x y, A x y * alexander (n + 1) (bump V e u) x y - A' x y * alexander (n + 1) V x y =
        -e * ((x - y) * (x - y)) * (binaryForm n g x y * binaryForm n g y x) := by
  have isForm : ∀ (W : Matrix) (p q : Nat → Int), IsForm n fun x y => pair (n + 1) (pencil W x y) p q := fun W p q =>
    .sum fun r hr => (det_row_isForm n r hr W (fun i j => -W j i) q).scale (p r)
  have speed : ∀ W : Matrix, IsForm (n + 1) fun x y => (x - y) * pair (n + 1) (pencil W x y) v v := fun W => by
    obtain ⟨a, ha⟩ := (isForm W v v).timesX.add ((isForm W v v).timesY.scale (-1))
    exact ⟨a, fun x y => by rw [← ha]; grind⟩
  have line : ∀ (W : Matrix) k x y, alexander (n + 1) (bump W k v) x y =
      (x - y) * pair (n + 1) (pencil W x y) v v * k + alexander (n + 1) W x y := fun W k x y => by
    rw [alexander, pencil_bump, det_push, alexander]; grind
  obtain ⟨g, hg⟩ := isForm V u v
  refine ⟨_, _, g, speed V, speed (bump V e u), line V, line (bump V e u), fun x y => ?_⟩
  have h := pair_law (n + 1) (pencil V x y) (e * (x - y)) u v
  rw [← pencil_bump, pair_swap n V u v] at h
  have s : (-1 : Int) ^ n = -1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rw [Int.pow_succ, Int.pow_mul]; simp [Int.one_pow]
  have hg1 := hg x y
  have hg2 := hg y x
  simp only at hg1 hg2
  rw [s, hg1, hg2] at h
  simp only [alexander]
  grind

theorem form_swap_at_minus_one (n : Nat) (hn : n % 2 = 1) (g : Nat → Int) : binaryForm n g (-1) 1 = -binaryForm n g 1 (-1) := by
  rw [show -binaryForm n g 1 (-1) = -1 * binaryForm n g 1 (-1) by omega, binaryForm, binaryForm, ← sumTo_mul]
  refine sumTo_congr fun i hi => ?_
  simp only [Int.one_pow]
  have s : (-1 : Int) ^ i * (-1) ^ (n - i) = -1 := by
    rw [← Int.pow_add, show i + (n - i) = 2 * (n / 2) + 1 by omega, Int.pow_succ, Int.pow_mul]; simp [Int.one_pow]
  have t : (-1 : Int) ^ (n - i) * (-1) ^ (n - i) = 1 := by
    rw [← Int.pow_add, show n - i + (n - i) = 2 * (n - i) by omega, Int.pow_mul]; simp [Int.one_pow]
  have : (-1 : Int) ^ i = -(-1) ^ (n - i) := by
    have : (-1 : Int) ^ i * ((-1) ^ (n - i) * (-1) ^ (n - i)) = -1 * (-1) ^ (n - i) := by rw [← s]; grind
    rw [t] at this; omega
  rw [this]; grind

/-- **The sign rule.** At `x = 1`, `y = -1` the polynomials become determinants with a sign, and `A B' - A' B` is `4 s²` times the sign `e` of the change:
the sign depends on the crossing alone, and is the same for every change of a route. -/
theorem sign_rule {n : Nat} (hn : n % 2 = 1) {A B A' B' : Int → Int → Int} {g : Nat → Int} {e : Int}
    (h : ∀ x y, A x y * B' x y - A' x y * B x y = -e * ((x - y) * (x - y)) * (binaryForm n g x y * binaryForm n g y x)) :
    A 1 (-1) * B' 1 (-1) - A' 1 (-1) * B 1 (-1) = 4 * e * (binaryForm n g 1 (-1) * binaryForm n g 1 (-1)) := by
  rw [h, form_swap_at_minus_one n hn]; grind

/-- **The last change.** If the next stage is the unknot for every `k`, its polynomial is `(x y)^h` with `2 h = n + 1`. Then `A` itself, up to that power, is
`(x - y)² g(x, y) g(y, x)` or its negative. In one variable: `A = ±(t - 2 + 1/t) g(t) g(1/t)`. -/
theorem norm_law_last {n h : Nat} {A B A' B' : Int → Int → Int} {g : Nat → Int} {e : Int}
    (law : ∀ x y, A x y * B' x y - A' x y * B x y = -e * ((x - y) * (x - y)) * (binaryForm n g x y * binaryForm n g y x))
    (trivial : ∀ k x y, A' x y * k + B' x y = (x * y) ^ h) (x y : Int) :
    A x y * (x * y) ^ h = -e * ((x - y) * (x - y)) * (binaryForm n g x y * binaryForm n g y x) := by
  have h0 := trivial 0 x y
  have h1 := trivial 1 x y
  have a : A' x y = 0 := by omega
  have b : B' x y = (x * y) ^ h := by omega
  rw [← law, a, b]; simp

/-- **Two changes before the end.** At whole numbers `x`, `y` where `A` vanishes modulo `p`, `B` is, up to the sign of the two changes, a quotient of
values of `g(x, y) g(y, x)`. -/
theorem norm_law_before_last {n m : Nat} {A B A' B' : Int → Int → Int} {f g : Nat → Int} {d e : Int} {x y p : Int} {h : Nat}
    (law : A x y * B' x y - A' x y * B x y = -d * ((x - y) * (x - y)) * (binaryForm n g x y * binaryForm n g y x))
    (last : A' x y * (x * y) ^ h = -e * ((x - y) * (x - y)) * (binaryForm m f x y * binaryForm m f y x)) (hp : p ∣ A x y) :
    p ∣ (x - y) * (x - y) * (e * (binaryForm m f x y * binaryForm m f y x) * B x y + d * (x * y) ^ h * (binaryForm n g x y * binaryForm n g y x)) := by
  obtain ⟨c, hc⟩ := hp
  refine ⟨-(c * B' x y * (x * y) ^ h), ?_⟩
  rw [hc] at law
  have : (p * c * B' x y - A' x y * B x y) * (x * y) ^ h =
      -d * ((x - y) * (x - y)) * (binaryForm n g x y * binaryForm n g y x) * (x * y) ^ h := by rw [law]
  generalize (x * y) ^ h = z at *
  generalize binaryForm n g x y * binaryForm n g y x = r at *
  generalize binaryForm m f x y * binaryForm m f y x = q at *
  generalize A' x y = a at *
  clear law
  have : p * (c * B' x y * z) = a * z * B x y + -d * ((x - y) * (x - y)) * r * z := by grind
  rw [last] at this
  grind

#print axioms norm_law
#print axioms sign_rule
#print axioms norm_law_last
#print axioms norm_law_before_last

end KnotCert
