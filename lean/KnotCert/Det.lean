/-!
# Determinants of whole-number matrices

A matrix is a function `Nat → Nat → Int` of which only the entries below `n` matter. `det` expands along the first
row. What is proved is what the step law needs: a determinant is linear in each row (`det_row`), it vanishes when two
rows agree (`det_same`), and Cramer's rule in both directions (`det_solve`, `det_cramer`).
-/

namespace KnotCert

/-! ## Finite sums -/

def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_congr {n : Nat} {f g : Nat → Int} (h : ∀ i < n, f i = g i) : sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; rw [ih fun i hi => h i (by omega), h n (by omega)]

theorem sumTo_zero {n : Nat} {f : Nat → Int} (h : ∀ i < n, f i = 0) : sumTo n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; rw [ih fun i hi => h i (by omega), h n (by omega)]; rfl

theorem sumTo_add (n : Nat) (f g : Nat → Int) : sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; grind

theorem sumTo_mul (n : Nat) (c : Int) (f : Nat → Int) : sumTo n (fun i => c * f i) = c * sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, ih]; grind

theorem sumTo_front (n : Nat) (f : Nat → Int) : sumTo (n + 1) f = f 0 + sumTo n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih]; simp only [sumTo]; grind

theorem sumTo_swap (n m : Nat) (f : Nat → Nat → Int) :
    sumTo n (fun i => sumTo m (f i)) = sumTo m (fun j => sumTo n fun i => f i j) := by
  induction n with
  | zero => simp only [sumTo]; exact (sumTo_zero fun _ _ => rfl).symm
  | succ n ih => simp only [sumTo, ih]; rw [← sumTo_add]

/-! ## The determinant -/

abbrev Matrix := Nat → Nat → Int

/-- Skip the number `j`. -/
def skip (j k : Nat) : Nat := if k < j then k else k + 1

/-- Leave out the first row and column `j`. -/
def minor (M : Matrix) (j : Nat) : Matrix := fun i k => M (i + 1) (skip j k)

def alt : Nat → Int
  | 0 => 1
  | j + 1 => -alt j

def det : Nat → Matrix → Int
  | 0, _ => 1
  | n + 1, M => sumTo (n + 1) fun j => alt j * (M 0 j * det n (minor M j))

theorem skip_lt {n j k : Nat} (h : k < n) : skip j k < n + 1 := by simp only [skip]; split <;> omega

theorem det_congr : ∀ {n : Nat} {M N : Matrix}, (∀ i < n, ∀ j < n, M i j = N i j) → det n M = det n N
  | 0, _, _, _ => rfl
  | n + 1, M, N, h => by
    refine sumTo_congr fun j hj => ?_
    have e : det n (minor M j) = det n (minor N j) := det_congr fun i hi k hk => h _ (by omega) _ (skip_lt hk)
    rw [h 0 (by omega) j hj, e]

/-- Row `r` replaced by `v`. -/
def withRow (M : Matrix) (r : Nat) (v : Nat → Int) : Matrix := fun i j => if i = r then v j else M i j

theorem minor_withRow (M : Matrix) (r : Nat) (v : Nat → Int) (j : Nat) :
    minor (withRow M (r + 1) v) j = withRow (minor M j) r fun k => v (skip j k) := by
  funext i k; simp only [minor, withRow, Nat.add_right_cancel_iff]

/-- The determinant is linear in each row. -/
theorem det_row : ∀ {n r : Nat} (_ : r < n) (M : Matrix) (c : Int) (v w : Nat → Int),
    det n (withRow M r fun j => v j + c * w j) = det n (withRow M r v) + c * det n (withRow M r w)
  | n + 1, 0, _, M, c, v, w => by
    simp only [det]
    rw [← sumTo_mul, ← sumTo_add]
    refine sumTo_congr fun j _ => ?_
    have e : ∀ v, minor (withRow M 0 v) j = minor M j := fun v => by funext i k; simp [minor, withRow]
    rw [e, e, e]; simp only [withRow, if_true]; grind
  | n + 1, r + 1, h, M, c, v, w => by
    simp only [det]
    rw [← sumTo_mul, ← sumTo_add]
    refine sumTo_congr fun j _ => ?_
    have e : ∀ v, withRow M (r + 1) v 0 j = M 0 j := fun v => by simp [withRow]
    rw [e, e, e, minor_withRow, minor_withRow, minor_withRow,
      det_row (by omega) (minor M j) c (fun k => v (skip j k)) fun k => w (skip j k)]
    grind

theorem withRow_self (M : Matrix) (r : Nat) : withRow M r (M r) = M := by
  funext i j; simp only [withRow]; split
  · next h => rw [h]
  · rfl

theorem withRow_twice (M : Matrix) (r : Nat) (v w : Nat → Int) : withRow (withRow M r v) r w = withRow M r w := by
  funext i j; simp only [withRow]; split <;> rfl

theorem withRow_comm (M : Matrix) {r s : Nat} (h : r ≠ s) (v w : Nat → Int) :
    withRow (withRow M r v) s w = withRow (withRow M s w) r v := by
  funext i j; simp only [withRow]; split <;> split <;> first | rfl | omega

theorem det_scale {n r : Nat} (h : r < n) (M : Matrix) (c : Int) (w : Nat → Int) :
    det n (withRow M r fun j => c * w j) = c * det n (withRow M r w) := by
  have h0 := det_row h M (-1) w w
  have h1 := det_row h M c (fun j => w j + -1 * w j) w
  rw [h0] at h1
  have : (fun j => w j + -1 * w j + c * w j) = fun j => c * w j := by funext j; grind
  rw [this] at h1; grind

/-- Terms that cancel in pairs. -/
theorem sum_pairs (g : Nat → Nat → Int) (h : ∀ j k, j ≤ k → g j k = -g (k + 1) j) :
    ∀ n, sumTo (n + 1) (fun j => sumTo n (g j)) = 0
  | 0 => by simp [sumTo]
  | n + 1 => by
    have ih := sum_pairs g h n
    simp only [sumTo] at ih ⊢
    rw [sumTo_add]
    have e : sumTo n (fun j => g j n) = -1 * sumTo n (g (n + 1)) := by
      rw [← sumTo_mul]; exact sumTo_congr fun j hj => by rw [h j n (by omega)]; grind
    rw [e, h n n (Nat.le_refl _)]; grind

theorem skip_skip {j k : Nat} (h : j ≤ k) (i : Nat) : skip j (skip k i) = skip (k + 1) (skip j i) := by
  simp only [skip]; repeat' split
  all_goals omega

theorem alt_add (j k : Nat) : alt (j + 1) * alt k = -(alt j * alt k) := by simp only [alt]; grind

/-- Two equal rows next to each other. -/
theorem det_next : ∀ {n r : Nat} {M : Matrix}, r + 1 < n → (∀ j < n, M r j = M (r + 1) j) → det n M = 0
  | 0, _, _, h, _ => by omega
  | 1, _, _, h, _ => by omega
  | n + 2, 0, M, _, he => by
    have e : det (n + 2) M = sumTo (n + 2) fun j => sumTo (n + 1) fun k =>
        alt j * alt k * (M 0 j * M 0 (skip j k) * det n (minor (minor M j) k)) := by
      rw [det]
      refine sumTo_congr fun j _ => ?_
      rw [det, ← sumTo_mul, ← sumTo_mul]
      refine sumTo_congr fun k hk => ?_
      have : minor M j 0 k = M 0 (skip j k) := (he _ (skip_lt hk)).symm
      rw [this]; grind
    rw [e]
    refine sum_pairs _ (fun j k h => ?_) (n + 1)
    have e1 : minor (minor M j) k = minor (minor M (k + 1)) j := by
      funext i l; simp only [minor, skip_skip h]
    have e2 : skip j k = k + 1 := by simp only [skip]; rw [if_neg (by omega)]
    have e3 : skip (k + 1) j = j := by simp only [skip]; rw [if_pos (by omega)]
    rw [e1, e2, e3, alt_add]; grind
  | n + 1, r + 1, M, h, he => by
    rw [det]
    refine sumTo_zero fun j _ => ?_
    rw [det_next (n := n) (r := r) (by omega) fun k hk => he _ (skip_lt hk)]; simp

/-- Swapping two neighbouring rows changes the sign. -/
theorem det_swap {n r : Nat} (h : r + 1 < n) (M : Matrix) (v w : Nat → Int) :
    det n (withRow (withRow M r v) (r + 1) w) = -det n (withRow (withRow M r w) (r + 1) v) := by
  have hr : r < n := by omega
  have hne : r ≠ r + 1 := by omega
  have same : ∀ v, det n (withRow (withRow M r v) (r + 1) v) = 0 := fun v =>
    det_next h fun j _ => by simp [withRow]
  have h1 := same fun j => v j + 1 * w j
  rw [det_row h, withRow_comm _ hne, det_row hr, withRow_comm _ hne _ w, det_row hr] at h1
  rw [← withRow_comm _ hne, ← withRow_comm _ hne, ← withRow_comm _ hne, ← withRow_comm _ hne, same, same] at h1
  grind

/-- Two equal rows. -/
theorem det_same {n : Nat} : ∀ {d r : Nat} {M : Matrix}, r + d + 1 < n → (∀ j < n, M r j = M (r + d + 1) j) → det n M = 0
  | 0, _, _, h, he => det_next h he
  | d + 1, r, M, h, he => by
    rw [show r + (d + 1) + 1 = r + d + 1 + 1 by omega] at h he
    have e : withRow (withRow M (r + d + 1) (M (r + d + 1))) (r + d + 1 + 1) (M (r + d + 1 + 1)) = M := by
      rw [withRow_self, withRow_self]
    rw [← e, det_swap h, det_same (d := d) (r := r) (by omega) fun j hj => ?_]
    · rfl
    · have := he j hj
      simp only [withRow]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos trivial]; exact this

theorem det_repeat {n r s : Nat} {M : Matrix} (hr : r < n) (hs : s < n) (h : r ≠ s) (he : ∀ j < n, M r j = M s j) :
    det n M = 0 := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h; exact det_same (d := d) hs he
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h; exact det_same (d := d) hr fun j hj => (he j hj).symm

/-! ## Cramer's rule -/

/-- `M` with the column `u` in front, and its row `i` once more on top. -/
def tower (M : Matrix) (u : Nat → Int) (i : Nat) : Matrix := fun r c =>
  let r' := match r with | 0 => i | r + 1 => r
  match c with | 0 => u r' | c + 1 => M r' c

/-- `M w = det M · u` has a solution in whole numbers. -/
theorem det_solve (n : Nat) (M : Matrix) (u : Nat → Int) :
    ∃ w : Nat → Int, ∀ i < n, sumTo n (fun j => M i j * w j) = det n M * u i := by
  refine ⟨fun j => alt j * det n (fun r k => tower M u 0 (r + 1) (skip (j + 1) k)), fun i hi => ?_⟩
  have h := det_repeat (n := n + 1) (r := 0) (s := i + 1) (M := tower M u i) (by omega) (by omega) (by omega)
    fun j _ => rfl
  rw [det, sumTo_front] at h
  have e0 : det n (minor (tower M u i) 0) = det n M := det_congr fun r _ k _ => by simp [minor, tower, skip]
  have e1 : sumTo n (fun j => alt (j + 1) * (tower M u i 0 (j + 1) * det n (minor (tower M u i) (j + 1)))) =
      -1 * sumTo n (fun j => M i j * (alt j * det n (fun r k => tower M u 0 (r + 1) (skip (j + 1) k)))) := by
    rw [← sumTo_mul]
    refine sumTo_congr fun j _ => ?_
    have : minor (tower M u i) (j + 1) = fun r k => tower M u 0 (r + 1) (skip (j + 1) k) := rfl
    rw [this]; simp only [alt, tower]; grind
  rw [e0, e1] at h
  have e2 : alt 0 * (tower M u i 0 0 * det n M) = det n M * u i := by simp only [alt, tower]; grind
  rw [e2] at h
  generalize sumTo n _ = s at h ⊢
  omega

/-- A row can be replaced by a combination of all rows. -/
theorem det_combine {n r : Nat} (hr : r < n) (M : Matrix) (z : Nat → Int) : ∀ m ≤ n,
    det n (withRow M r fun j => sumTo m fun i => z i * M i j) = if r < m then z r * det n M else 0
  | 0, _ => by
    simp only [sumTo]
    have := det_scale hr M 0 fun _ => 0
    simp at this; simpa using this
  | m + 1, hm => by
    have ih := det_combine hr M z m (by omega)
    simp only [sumTo]
    rw [det_row hr M (z m) (fun j => sumTo m fun i => z i * M i j) (M m), ih]
    by_cases h : r = m
    · subst h; rw [withRow_self]; simp
    · have h0 : det n (withRow M r (M m)) = 0 :=
        det_repeat (r := r) (s := m) hr (by omega) h fun j _ => by simp [withRow, Ne.symm h]
      rw [h0]
      by_cases h' : r < m
      · rw [if_pos h', if_pos (by omega)]; simp
      · rw [if_neg h', if_neg (by omega)]; simp

/-- If `k v` is the combination `z` of the rows, `k` times the determinant with `v` in row `r` is `z r` times `det M`. -/
theorem det_cramer {n r : Nat} (hr : r < n) {M : Matrix} {z v : Nat → Int} {k : Int}
    (h : ∀ j < n, sumTo n (fun i => z i * M i j) = k * v j) : k * det n (withRow M r v) = z r * det n M := by
  rw [← det_scale hr]
  have := det_combine hr M z n (Nat.le_refl _)
  rw [if_pos hr] at this
  rw [← this]
  refine det_congr fun i _ j hj => ?_
  simp only [withRow]; split
  · exact (h j hj).symm
  · rfl

/-! ## Adding a multiple of a square -/

/-- The form of `G` with `c u²` added. -/
def bump (G : Matrix) (c : Int) (u : Nat → Int) : Matrix := fun i j => G i j + c * (u i * u j)

/-- How fast the determinant grows when `v²` is added. -/
def climb (n : Nat) (G : Matrix) (v : Nat → Int) : Int := sumTo n fun r => v r * det n (withRow G r v)

theorem det_bump (n : Nat) (G : Matrix) (y : Int) (v : Nat → Int) :
    det n (bump G y v) = det n G + y * climb n G v := by
  let P : Nat → Matrix := fun m i j => if i < m then G i j + y * (v i * v j) else G i j
  have key : ∀ m < n, ∀ k ≤ m, det n (withRow (P k) m v) = det n (withRow G m v) := by
    intro m hm k
    induction k with
    | zero => intro _; simp [P]
    | succ k ih =>
      intro hk
      have hne : k ≠ m := by omega
      have e : withRow (P (k + 1)) m v = withRow (withRow (P k) m v) k fun j => withRow (P k) m v k j + (y * v k) * v j := by
        funext i j; simp only [P, withRow]
        by_cases h1 : i = m
        · subst h1; simp [Ne.symm hne]
        · by_cases h2 : i = k
          · subst h2; simp [h1]; grind
          · simp only [h1, h2, if_false]
            by_cases h3 : i < k
            · rw [if_pos (by omega), if_pos h3]
            · rw [if_neg (by omega), if_neg h3]
      rw [e, det_row (by omega), withRow_self, ih (by omega)]
      have h0 : det n (withRow (withRow (P k) m v) k v) = 0 :=
        det_repeat (r := k) (s := m) (by omega) hm hne fun j _ => by simp [withRow, Ne.symm hne]
      rw [h0]; simp
  have main : ∀ m ≤ n, det n (P m) = det n G + y * sumTo m fun r => v r * det n (withRow G r v) := by
    intro m
    induction m with
    | zero => intro _; simp [P, sumTo]
    | succ m ih =>
      intro hm
      have e : P (m + 1) = withRow (P m) m fun j => P m m j + (y * v m) * v j := by
        funext i j; simp only [P, withRow]
        by_cases h2 : i = m
        · subst h2; simp; grind
        · simp only [h2, if_false]
          by_cases h3 : i < m
          · rw [if_pos (by omega), if_pos h3]
          · rw [if_neg (by omega), if_neg h3]
      rw [e, det_row (by omega), withRow_self, ih (by omega), key m (by omega) m (Nat.le_refl _)]
      simp only [sumTo]; grind
  rw [climb, ← main n (Nat.le_refl _)]
  exact det_congr fun i hi j _ => by simp [P, bump, hi]

theorem bump_add (G : Matrix) (x y : Int) (v : Nat → Int) : bump (bump G x v) y v = bump G (x + y) v := by
  funext i j; simp only [bump]; grind

theorem bump_comm (G : Matrix) (x y : Int) (u v : Nat → Int) : bump (bump G x u) y v = bump (bump G y v) x u := by
  funext i j; simp only [bump]; grind

theorem climb_bump (n : Nat) (G : Matrix) (y : Int) (v : Nat → Int) : climb n (bump G y v) v = climb n G v := by
  have h := det_bump n (bump G y v) 1 v
  rw [bump_add, det_bump, det_bump] at h; grind

/-! ## The step law -/

theorem step_core {n : Nat} {G : Matrix} (hG : ∀ i < n, ∀ j < n, G i j = G j i) (c : Int) (u v : Nat → Int)
    (h : det n G ≠ 0) (h' : det n (bump G c u) ≠ 0) :
    ∃ g : Int, climb n G v * det n (bump G c u) - climb n (bump G c u) v * det n G = c * (g * g) := by
  obtain ⟨w, hw⟩ := det_solve n G u
  obtain ⟨s, hs⟩ := det_solve n G v
  have rows : ∀ {z t : Nat → Int}, (∀ i < n, sumTo n (fun j => G i j * z j) = det n G * t i) →
      ∀ j < n, sumTo n (fun i => z i * G i j) = det n G * t j := fun h j hj => by
    rw [← h j hj]; exact sumTo_congr fun i hi => by rw [hG i hi j hj]; grind
  have replace : ∀ {z t : Nat → Int}, (∀ i < n, sumTo n (fun j => G i j * z j) = det n G * t i) →
      ∀ r < n, det n (withRow G r t) = z r := fun hz r hr => by
    have := det_cramer hr (rows hz)
    exact Int.eq_of_mul_eq_mul_left h (by rw [this]; grind)
  have climbs : ∀ {z t : Nat → Int}, (∀ i < n, sumTo n (fun j => G i j * z j) = det n G * t i) →
      climb n G t = sumTo n fun r => t r * z r := fun hz =>
    sumTo_congr fun r hr => by rw [replace hz r hr]
  have hu := climbs hw
  have hv := climbs hs
  have hb := det_bump n G c u
  rw [hu] at hb
  -- the same number from both sides
  have cross : sumTo n (fun r => v r * w r) = sumTo n fun r => u r * s r := by
    refine Int.eq_of_mul_eq_mul_left h ?_
    rw [← sumTo_mul, ← sumTo_mul]
    have e1 : sumTo n (fun r => det n G * (v r * w r)) = sumTo n fun i => sumTo n fun j => w i * (G i j * s j) :=
      sumTo_congr fun i hi => by rw [sumTo_mul, hs i hi]; grind
    have e2 : sumTo n (fun r => det n G * (u r * s r)) = sumTo n fun j => sumTo n fun i => w i * (G i j * s j) :=
      sumTo_congr fun j hj => by
        have := rows hw j hj
        have e : sumTo n (fun i => w i * (G i j * s j)) = s j * sumTo n fun i => w i * G i j := by
          rw [← sumTo_mul]; exact sumTo_congr fun i _ => by grind
        rw [e, this]; grind
    rw [e1, e2, sumTo_swap]
  generalize hγ : sumTo n (fun r => u r * s r) = γ at cross
  generalize hα : sumTo n (fun r => u r * w r) = α at hb
  -- the solution for the new matrix
  have new : ∀ j < n, sumTo n (fun i => (det n (bump G c u) * s i + -(c * γ) * w i) * bump G c u i j) =
      (det n (bump G c u) * det n G) * v j := fun j hj => by
    have e : sumTo n (fun i => (det n (bump G c u) * s i + -(c * γ) * w i) * bump G c u i j) =
        det n (bump G c u) * (sumTo n (fun i => s i * G i j) + c * u j * sumTo n fun r => u r * s r) +
        -(c * γ) * (sumTo n (fun i => w i * G i j) + c * u j * sumTo n fun r => u r * w r) := by
      rw [← sumTo_mul, ← sumTo_mul, ← sumTo_add, ← sumTo_add, ← sumTo_mul, ← sumTo_mul, ← sumTo_add]
      exact sumTo_congr fun i _ => by simp only [bump]; grind
    rw [e, rows hs j hj, rows hw j hj, hγ, hα, hb]; grind
  have each : ∀ r < n, det n G * det n (withRow (bump G c u) r v) = det n (bump G c u) * s r + -(c * γ) * w r :=
    fun r hr => by
      have := det_cramer hr new
      exact Int.eq_of_mul_eq_mul_left h' (by grind)
  have hv' : det n G * climb n (bump G c u) v = det n (bump G c u) * climb n G v - c * (γ * γ) := by
    rw [climb, ← sumTo_mul, hv]
    have e : sumTo n (fun i => det n G * (v i * det n (withRow (bump G c u) i v))) =
        sumTo n fun i => det n (bump G c u) * (v i * s i) + -(c * γ) * (v i * w i) :=
      sumTo_congr fun r hr => by have := each r hr; grind
    rw [e, sumTo_add, sumTo_mul, sumTo_mul, cross]; grind
  exact ⟨γ, by grind⟩

/-- **The step law for matrices.** Add `y v²` to a symmetric whole-number form, before and after adding `c u²`. The two
determinants are `b + y a` and `b' + y a'`, and `a b' - a' b` is `c` times a square. -/
theorem step_law {n : Nat} {G : Matrix} (hG : ∀ i < n, ∀ j < n, G i j = G j i) (c : Int) (u v : Nat → Int) :
    ∃ g : Int, climb n G v * det n (bump G c u) - climb n (bump G c u) v * det n G = c * (g * g) := by
  by_cases h1 : climb n G v = 0 ∧ det n G = 0
  · exact ⟨0, by rw [h1.1, h1.2]; simp⟩
  by_cases h2 : climb n (bump G c u) v = 0 ∧ det n (bump G c u) = 0
  · exact ⟨0, by rw [h2.1, h2.2]; simp⟩
  have shift : ∀ y : Int, det n G + y * climb n G v ≠ 0 → det n (bump G c u) + y * climb n (bump G c u) v ≠ 0 →
      ∃ g : Int, climb n G v * det n (bump G c u) - climb n (bump G c u) v * det n G = c * (g * g) := by
    intro y a1 a2
    obtain ⟨g, hg⟩ := step_core (G := bump G y v) (fun i hi j hj => by simp only [bump, hG i hi j hj]; grind) c u v
      (by rwa [det_bump]) (by rwa [bump_comm, det_bump])
    rw [bump_comm G y c, climb_bump, climb_bump, det_bump n G y v, det_bump n (bump G c u) y v] at hg
    exact ⟨g, by grind⟩
  generalize climb n G v = a at *
  generalize climb n (bump G c u) v = a' at *
  generalize det n G = b at *
  generalize det n (bump G c u) = b' at *
  by_cases p0 : b ≠ 0 ∧ b' ≠ 0
  · exact shift 0 (by omega) (by omega)
  by_cases p1 : b + a ≠ 0 ∧ b' + a' ≠ 0
  · exact shift 1 (by omega) (by omega)
  · exact shift 2 (by omega) (by omega)

end KnotCert