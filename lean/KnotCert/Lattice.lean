/-!
# Rows of vectors of square 2 in a standard lattice

A vector of `ℤ^N` is a function `Nat → Int` of which only the first `N` values count. In a chain of vectors of square 2,
each has product -1 with the next one and 0 with the others. From four on, such a chain is `e₀ - e₁, e₁ - e₂, ...` up to
signs and the order of the coordinates (`chain_columns`). Short vectors orthogonal to the chain vanish on its coordinates,
so the chain and its coordinates can be taken away (`strip`). What is left does not depend on the length of the chain.
-/

namespace KnotCert

def upto : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => upto n f + f n

/-- The standard product on `ℤ^N`. -/
def dot (N : Nat) (x y : Nat → Int) : Int := upto N fun i => x i * y i

theorem upto_congr {f g : Nat → Int} : ∀ {n : Nat}, (∀ i < n, f i = g i) → upto n f = upto n g
  | 0, _ => rfl
  | n + 1, h => by rw [upto, upto, upto_congr fun i hi => h i (by omega), h n (by omega)]

theorem upto_zero : ∀ n : Nat, (upto n fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by rw [upto, upto_zero n]; rfl

theorem upto_add (f g : Nat → Int) : ∀ n : Nat, (upto n fun i => f i + g i) = upto n f + upto n g
  | 0 => rfl
  | n + 1 => by simp only [upto, upto_add f g n]; omega

theorem upto_mul (r : Int) (f : Nat → Int) : ∀ n : Nat, (upto n fun i => r * f i) = r * upto n f
  | 0 => by simp [upto]
  | n + 1 => by simp only [upto, upto_mul r f n, Int.mul_add]

theorem upto_nonneg {f : Nat → Int} : ∀ {n : Nat}, (∀ i < n, 0 ≤ f i) → 0 ≤ upto n f
  | 0, _ => Int.le_refl _
  | n + 1, h => by
    have := upto_nonneg (n := n) fun i hi => h i (by omega)
    have := h n (by omega)
    simp only [upto]; omega

/-- A sum of nonnegative numbers that is 0 has only zeros. -/
theorem upto_all_zero {f : Nat → Int} : ∀ {n : Nat}, (∀ i < n, 0 ≤ f i) → upto n f = 0 → ∀ i < n, f i = 0
  | 0, _, _, i, hi => by omega
  | n + 1, h, h0, i, hi => by
    have h1 := upto_nonneg (n := n) fun i hi => h i (by omega)
    have h2 := h n (by omega)
    simp only [upto] at h0
    by_cases e : i = n
    · subst e; omega
    · exact upto_all_zero (n := n) (fun i hi => h i (by omega)) (by omega) i (by omega)

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (a := -a) (b := -a) (by omega) (by omega); rwa [Int.neg_mul_neg] at this

theorem sq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  rcases Int.mul_eq_zero.mp h with h | h <;> exact h

theorem dot_comm (N : Nat) (x y : Nat → Int) : dot N x y = dot N y x :=
  upto_congr fun _ _ => Int.mul_comm _ _

/-- Taking `n` different places out of a sum. -/
theorem split_places : ∀ (n : Nat) {N : Nat} (c : Nat → Nat), (∀ i < n, c i < N) →
    (∀ i < n, ∀ j < n, c i = c j → i = j) →
    n ≤ N ∧ ∃ d : Nat → Nat, (∀ i < N - n, d i < N ∧ ∀ j < n, d i ≠ c j) ∧
      ∀ f : Nat → Int, upto N f = upto n (fun i => f (c i)) + upto (N - n) fun i => f (d i)
  | 0, N, c, _, _ => ⟨Nat.zero_le _, id, fun i hi => ⟨by simpa using hi, by simp⟩, fun f => by simp [upto]⟩
  | n + 1, 0, c, h, _ => by have := h 0 (by omega); omega
  | n + 1, N + 1, c, h, inj => by
    let σ : Nat → Nat := fun x => if x = c n then N else x
    let c' : Nat → Nat := fun i => if c i = N then c n else c i
    have hcn := h n (by omega)
    have hne : ∀ i < n, c i ≠ c n := fun i hi e => by have := inj i (by omega) n (by omega) e; omega
    have hσ : ∀ i < n, σ (c' i) = c i := fun i hi => by
      simp only [σ, c']; have := hne i hi; split
      · next e => rw [if_pos rfl]; exact e.symm
      · rfl
    have hc' : ∀ i < n, c' i < N := fun i hi => by
      simp only [c']; have := hne i hi; have := h i (by omega); split <;> omega
    obtain ⟨h1, d, h2, h3⟩ := split_places n (N := N) c' hc' fun i hi j hj e => by
      refine inj i (by omega) j (by omega) ?_
      rw [← hσ i hi, ← hσ j hj, e]
    have swap : ∀ (f : Nat → Int) (m : Nat), m ≤ N → c n < N →
        (upto m fun i => f (σ i)) = upto m f + if c n < m then f N - f (c n) else 0 := by
      intro f m
      induction m with
      | zero => intro _ _; simp [upto]
      | succ m ih =>
        intro hm hc
        simp only [upto, ih (by omega) hc, σ]
        by_cases e : m = c n
        · subst e; rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]; omega
        · rw [if_neg e]
          by_cases e' : c n < m
          · rw [if_pos e', if_pos (by omega)]; omega
          · rw [if_neg e', if_neg (by omega)]; omega
    refine ⟨by omega, fun i => σ (d i), fun i hi => ?_, fun f => ?_⟩
    · obtain ⟨h4, h5⟩ := h2 i (by omega)
      refine ⟨by simp only [σ]; split <;> omega, fun j hj => ?_⟩
      by_cases ej : j = n
      · subst ej; simp only [σ]; split
        · omega
        · assumption
      · have h6 := h5 j (by omega)
        intro e
        rw [← hσ j (by omega)] at e
        have h7 := hc' j (by omega)
        refine h6 ?_
        simp only [σ] at e
        split at e <;> split at e <;> omega
    · have e1 : upto (N + 1) f = (upto N fun i => f (σ i)) + f (c n) := by
        rcases Nat.lt_or_ge (c n) N with hc | hc
        · rw [swap f N (Nat.le_refl _) hc, if_pos hc, upto]; omega
        · have : c n = N := by omega
          rw [upto, this]; congr 1
          refine upto_congr fun i hi => ?_
          simp only [σ]; rw [if_neg (by omega)]
      rw [e1, h3, upto, show N + 1 - (n + 1) = N - n by omega]
      have e2 : (upto n fun i => f (σ (c' i))) = upto n fun i => f (c i) :=
        upto_congr fun i hi => by rw [hσ i hi]
      rw [e2]; dsimp only; omega

/-- Some of the squares are at most all of them. -/
theorem part_le {n N : Nat} {c : Nat → Nat} (h : ∀ i < n, c i < N) (inj : ∀ i < n, ∀ j < n, c i = c j → i = j)
    (y : Nat → Int) : upto n (fun i => y (c i) * y (c i)) ≤ dot N y y := by
  obtain ⟨_, d, _, h2⟩ := split_places n c h inj
  have := h2 fun i => y i * y i
  have := upto_nonneg (n := N - n) (f := fun i => y (d i) * y (d i)) fun i _ => sq_nonneg _
  simp only [dot]; omega

/-- `x` is `± e_a ± e_b`. -/
structure Root (N : Nat) (x : Nat → Int) (a b : Nat) : Prop where
  ha : a < N
  hb : b < N
  ne : a ≠ b
  va : x a = 1 ∨ x a = -1
  vb : x b = 1 ∨ x b = -1
  far : ∀ i < N, i ≠ a → i ≠ b → x i = 0

theorem Root.symm {N : Nat} {x : Nat → Int} {a b : Nat} (h : Root N x a b) : Root N x b a :=
  ⟨h.hb, h.ha, h.ne.symm, h.vb, h.va, fun i h1 h2 h3 => h.far i h1 h3 h2⟩

theorem pair_dot {N : Nat} {x : Nat → Int} {a b : Nat} (ha : a < N) (hb : b < N) (ne : a ≠ b)
    (far : ∀ i < N, i ≠ a → i ≠ b → x i = 0) (y : Nat → Int) : dot N x y = x a * y a + x b * y b := by
  obtain ⟨_, d, h1, h2⟩ := split_places 2 (N := N) (fun i => if i = 0 then a else b)
    (fun i _ => by split <;> assumption) (fun i hi j hj e => by
      have hi : i = 0 ∨ i = 1 := by omega
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp at e ⊢ <;> omega)
  rw [dot, h2, upto_congr (g := fun _ => 0) (n := N - 2) fun i hi => by
    obtain ⟨h3, h4⟩ := h1 i hi
    rw [far _ h3 (by have := h4 0 (by omega); simpa using this) (by have := h4 1 (by omega); simpa using this), Int.zero_mul]]
  simp [upto, upto_zero]

theorem Root.dot {N : Nat} {x : Nat → Int} {a b : Nat} (h : Root N x a b) (y : Nat → Int) :
    dot N x y = x a * y a + x b * y b := pair_dot h.ha h.hb h.ne h.far y

theorem one_place {N : Nat} {x : Nat → Int} {a : Nat} (ha : a < N) (y : Nat → Int) :
    ∃ r, dot N x y = x a * y a + r ∧ ((∀ i < N, i ≠ a → x i = 0) → r = 0) ∧
      ((∀ i, x i = y i) → 0 ≤ r ∧ (r = 0 → ∀ i < N, i ≠ a → x i = 0)) := by
  obtain ⟨_, d, h1, h2⟩ := split_places 1 (N := N) (fun _ => a) (fun _ _ => ha) (fun i hi j hj _ => by omega)
  refine ⟨_, by rw [KnotCert.dot, h2]; simp only [upto, Int.zero_add]; rfl, fun h => ?_, fun h => ?_⟩
  · rw [upto_congr (g := fun _ => 0) fun i hi => by
      obtain ⟨h3, h4⟩ := h1 i hi; rw [h _ h3 (h4 0 (by omega)), Int.zero_mul], upto_zero]
  · have e : (upto (N - 1) fun i => x (d i) * y (d i)) = upto (N - 1) fun i => x (d i) * x (d i) :=
      upto_congr fun i _ => by rw [← h]
    refine ⟨by rw [e]; exact upto_nonneg fun i _ => sq_nonneg _, fun h0 i hi hne => ?_⟩
    rw [e] at h0
    -- the test function that is 1 at `i`
    have := h2 fun j => if j = i then x i * x i else 0
    have h5 : ∀ j < N - 1, x (d j) = 0 := fun j hj => sq_zero (upto_all_zero (fun i _ => sq_nonneg _) h0 j hj)
    have e1 : (upto (N - 1) fun j => if d j = i then x i * x i else 0) = 0 := by
      rw [upto_congr (g := fun _ => 0) fun j hj => ?_, upto_zero]
      split
      · next e => rw [← e, h5 j hj]; rfl
      · rfl
    have e2 : ∀ n, i < n → (upto n fun j => if j = i then x i * x i else 0) = x i * x i := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro hn; simp only [upto]
        by_cases e : n = i
        · subst e
          rw [if_pos rfl, upto_congr (g := fun _ => 0) fun j hj => if_neg (by omega), upto_zero, Int.zero_add]
        · rw [ih (by omega), if_neg e, Int.add_zero]
    rw [e1, e2 N hi] at this
    simp only [upto] at this; rw [if_neg (fun h => hne h.symm)] at this
    exact sq_zero (by omega)

theorem small_square {a : Int} (h : a * a ≤ 2) : a = 0 ∨ a = 1 ∨ a = -1 := by
  have h1 : a ≤ 1 := Classical.byContradiction fun hn => by
    have := Int.mul_le_mul (a := 2) (b := 2) (c := a) (d := a) (by omega) (by omega) (by omega) (by omega); omega
  have h2 : -1 ≤ a := Classical.byContradiction fun hn => by
    have := Int.mul_le_mul (a := 2) (b := 2) (c := -a) (d := -a) (by omega) (by omega) (by omega) (by omega)
    rw [Int.neg_mul_neg] at this; omega
  omega

theorem dot_some {N : Nat} {x y : Nat → Int} (h : dot N x y ≠ 0) : ∃ a < N, x a ≠ 0 ∧ y a ≠ 0 :=
  Classical.byContradiction fun hn => h (by
    rw [dot, upto_congr (g := fun _ => 0) fun i hi => ?_, upto_zero]
    by_cases h1 : x i = 0
    · rw [h1, Int.zero_mul]
    · by_cases h2 : y i = 0
      · rw [h2, Int.mul_zero]
      · exact absurd ⟨i, hi, h1, h2⟩ hn)

/-- A vector of square 2 that does not vanish at `a`. -/
theorem root_at {N : Nat} {x : Nat → Int} (h : dot N x x = 2) {a : Nat} (ha : a < N) (hx : x a ≠ 0) : ∃ b, Root N x a b := by
  obtain ⟨r, h1, _, h2⟩ := one_place ha (x := x) x
  obtain ⟨h3, h4⟩ := h2 fun _ => rfl
  have hv := (small_square (a := x a) (by omega)).resolve_left hx
  have hr : r = 1 := by rcases hv with e | e <;> rw [e] at h1 <;> omega
  -- another place
  have : ∃ b < N, b ≠ a ∧ x b ≠ 0 := Classical.byContradiction fun hn => by
    obtain ⟨s, h5, h6, _⟩ := one_place ha (x := x) x
    have := h6 fun i hi hne => Classical.byContradiction fun h => hn ⟨i, hi, hne, h⟩
    omega
  obtain ⟨b, hb, hne, hxb⟩ := this
  let c : Nat → Nat := fun i => if i = 0 then a else b
  obtain ⟨_, d, h5, h6⟩ := split_places 2 (N := N) c (fun i _ => by simp only [c]; split <;> assumption) (fun i hi j hj e => by
      have hi : i = 0 ∨ i = 1 := by omega
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [c] at e ⊢ <;> omega)
  have h7 := h6 fun i => x i * x i
  have h8 := upto_nonneg (n := N - 2) (f := fun i => x (d i) * x (d i)) fun i _ => sq_nonneg _
  have h9 := part_le (n := 2) (N := N) (c := c) (fun i _ => by simp only [c]; split <;> assumption) (fun i hi j hj e => by
      have hi : i = 0 ∨ i = 1 := by omega
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [c] at e ⊢ <;> omega) x
  simp only [upto, c] at h9; simp at h9
  have hvb := (small_square (a := x b) (by have := sq_nonneg (x a); omega)).resolve_left hxb
  refine ⟨b, ha, hb, hne.symm, hv, hvb, fun i hi h1' h2' => Classical.byContradiction fun hxi => ?_⟩
  have h10 := part_le (n := 3) (N := N) (c := fun i' => if i' = 0 then a else if i' = 1 then b else i)
    (fun i _ => by split; assumption; split <;> assumption) (fun i hi j hj e => by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> simp at e ⊢ <;> omega) x
  simp only [upto] at h10; simp at h10
  have h11 : 0 < x i * x i := by
    have := sq_nonneg (x i)
    rcases Int.lt_or_eq_of_le this with h | h
    · exact h
    · exact absurd (sq_zero h.symm) hxi
  rcases hv with e | e <;> rcases hvb with e' | e' <;> rw [e, e'] at h10 <;> omega

/-- What is orthogonal to `± e_a ± e_b` has the same square at `a` and `b`. -/
theorem Root.even {N : Nat} {x y : Nat → Int} {a b : Nat} (h : Root N x a b) (h0 : KnotCert.dot N x y = 0) :
    y b = y a ∨ y b = -y a := by
  rw [h.dot] at h0
  rcases h.va with e | e <;> rcases h.vb with e' | e' <;> rw [e, e'] at h0 <;> omega

/-- If the product is -1, exactly one of the two places counts. -/
theorem Root.odd {N : Nat} {x y : Nat → Int} {a b : Nat} (h : Root N x a b) (h0 : KnotCert.dot N x y = -1) (ha : y a = 0) :
    y b = 1 ∨ y b = -1 := by
  rw [h.dot, ha] at h0
  rcases h.vb with e' | e' <;> rw [e'] at h0 <;> omega

/-- A chain of `m` vectors of square 2. -/
structure Twos (N m : Nat) (t : Nat → Nat → Int) : Prop where
  two : ∀ i < m, dot N (t i) (t i) = 2
  next : ∀ i, i + 1 < m → dot N (t i) (t (i + 1)) = -1
  far : ∀ i j, i + 2 ≤ j → j < m → dot N (t i) (t j) = 0

/-- The first `j` of them are `± e_{c i} ± e_{c (i + 1)}`. -/
structure Stretch (N j : Nat) (t : Nat → Nat → Int) (c : Nat → Nat) : Prop where
  root : ∀ i < j, Root N (t i) (c i) (c (i + 1))
  inj : ∀ i ≤ j, ∀ k ≤ j, c i = c k → i = k

theorem Stretch.lt {N j : Nat} {t : Nat → Nat → Int} {c : Nat → Nat} (h : Stretch N j t c) (hj : 0 < j) : ∀ i ≤ j, c i < N := by
  intro i hi
  match i with
  | 0 => exact (h.root 0 hj).ha
  | i + 1 => exact (h.root i (by omega)).hb

/-- What is orthogonal to the first `k` of them has the same square at the first `k + 1` places. -/
theorem Stretch.level {N j k : Nat} {t : Nat → Nat → Int} {c : Nat → Nat} (h : Stretch N j t c) (hk : k ≤ j) {y : Nat → Int}
    (hy : ∀ i < k, dot N (t i) y = 0) : ∀ i ≤ k, y (c i) = y (c 0) ∨ y (c i) = -y (c 0)
  | 0, _ => .inl rfl
  | i + 1, hi => by
    have h1 := Stretch.level h hk hy i (by omega)
    have h2 := (h.root i (by omega)).even (hy i (by omega))
    omega

/-- So if its square is at most `k`, it is 0 there. -/
theorem Stretch.zero {N j k : Nat} {t : Nat → Nat → Int} {c : Nat → Nat} (h : Stretch N j t c) (hj : 0 < j) (hk : k ≤ j)
    {y : Nat → Int} (hy : ∀ i < k, dot N (t i) y = 0) (h2 : dot N y y ≤ k) : ∀ i ≤ k, y (c i) = 0 := by
  have h1 := h.level hk hy
  have h3 := part_le (n := k + 1) (c := c) (fun i hi => h.lt hj i (by omega)) (fun i hi l hl => h.inj i (by omega) l (by omega)) y
  have e : ∀ n, n ≤ k + 1 → upto n (fun i => y (c i) * y (c i)) = n * (y (c 0) * y (c 0)) := by
    intro n
    induction n with
    | zero => intro _; simp [upto]
    | succ n ih =>
      intro hn
      rw [upto, ih (by omega), Int.natCast_succ, Int.add_mul, Int.one_mul]; congr 1
      rcases h1 n (by omega) with e | e <;> rw [e]
      exact Int.neg_mul_neg _ _
  rw [e _ (Nat.le_refl _)] at h3
  have h0 : y (c 0) = 0 := Classical.byContradiction fun hn => by
    have h4 : 1 ≤ y (c 0) * y (c 0) := by
      rcases Int.lt_or_eq_of_le (sq_nonneg (y (c 0))) with h | h
      · exact h
      · exact absurd (sq_zero h.symm) hn
    have := Int.mul_le_mul_of_nonneg_left h4 (c := ((k + 1 : Nat) : Int)) (by omega)
    omega
  intro i hi; have := h1 i hi; omega

/-- Adding the next vector, if it is 0 at the places so far but the last. -/
theorem Stretch.grow {N j : Nat} {t : Nat → Nat → Int} {c : Nat → Nat} (h : Stretch N (j + 1) t c)
    (h2 : dot N (t (j + 1)) (t (j + 1)) = 2) (h1 : dot N (t j) (t (j + 1)) = -1) (h0 : ∀ i ≤ j, t (j + 1) (c i) = 0) :
    ∃ c', Stretch N (j + 2) t c' := by
  have r := h.root j (by omega)
  have v := r.odd h1 (h0 j (Nat.le_refl _))
  obtain ⟨b, rb⟩ := root_at h2 r.hb (by omega)
  have hb : ∀ i ≤ j + 1, c i ≠ b := fun i hi e => by
    by_cases e' : i = j + 1
    · subst e'; exact rb.ne e
    · have h3 := h0 i (by omega); rw [e] at h3; have := rb.vb; omega
  refine ⟨fun i => if i = j + 2 then b else c i, fun i hi => ?_, fun i hi k hk e => ?_⟩
  · by_cases e : i = j + 1
    · subst e; rw [if_neg (by omega), if_pos rfl]; exact rb
    · rw [if_neg (by omega), if_neg (by omega)]; exact h.root i (by omega)
  · by_cases e1 : i = j + 2 <;> by_cases e2 : k = j + 2
    · omega
    · rw [if_pos e1, if_neg e2] at e; exact absurd e.symm (hb k (by omega))
    · rw [if_neg e1, if_pos e2] at e; exact absurd e (hb i (by omega))
    · rw [if_neg e1, if_neg e2] at e; exact h.inj i (by omega) k (by omega) e

theorem chain_columns {N m : Nat} {t : Nat → Nat → Int} (h : Twos N m t) (hm : 4 ≤ m) : ∃ c, Stretch N m t c := by
  -- the first two
  obtain ⟨a, ha, a0, a1⟩ := dot_some (x := t 0) (y := t 1) (N := N) (by rw [h.next 0 (by omega)]; decide)
  obtain ⟨z, r0⟩ := root_at (h.two 0 (by omega)) ha a0
  have r0 := r0.symm
  have hz : t 1 z = 0 := by
    have h1 := h.next 0 (by omega); rw [r0.dot] at h1
    obtain ⟨b, r1⟩ := root_at (h.two 1 (by omega)) ha a1
    by_cases e : t 1 z = 0
    · exact e
    · have hb : z = b := Classical.byContradiction fun hn => e (r1.far z r0.ha r0.ne hn)
      subst hb
      rcases r0.va with e | e <;> rcases r0.vb with e' | e' <;> rcases r1.va with e2 | e2 <;> rcases r1.vb with e3 | e3 <;>
        rw [e, e', e2, e3] at h1 <;> omega
  have A1 : Stretch N 1 t fun i => if i = 0 then z else a :=
    ⟨fun i hi => by have : i = 0 := by omega
                    subst this; exact r0,
     fun i hi k hk e => by
      have hi : i = 0 ∨ i = 1 := by omega
      have hk : k = 0 ∨ k = 1 := by omega
      have := r0.ne
      rcases hi with rfl | rfl <;> rcases hk with rfl | rfl <;> simp at e ⊢ <;> omega⟩
  obtain ⟨c, A2⟩ := A1.grow (j := 0) (h.two 1 (by omega)) (h.next 0 (by omega)) fun i hi => by
    have : i = 0 := by omega
    subst this; exact hz
  -- the third: here the fourth is needed
  have o2 := h.far 0 2 (by omega) (by omega)
  have s0 := A2.root 0 (by omega)
  have z0 : t 2 (c 0) = 0 := Classical.byContradiction fun hn => by
    obtain ⟨b, r2⟩ := root_at (h.two 2 (by omega)) s0.ha hn
    have e1 : t 2 (c 1) = t 2 (c 0) ∨ t 2 (c 1) = -t 2 (c 0) := s0.even o2
    have hb : c 1 = b := Classical.byContradiction fun hn' => by
      have := r2.far (c 1) s0.hb s0.ne.symm hn'; omega
    subst hb
    have h1 : dot N (t 2) (t 3) = -1 := h.next 2 (by omega)
    rw [r2.dot] at h1
    have e3 : t 3 (c 1) = t 3 (c 0) ∨ t 3 (c 1) = -t 3 (c 0) := s0.even (h.far 0 3 (by omega) (by omega))
    rcases r2.va with e | e <;> rcases r2.vb with e' | e' <;> rw [e, e'] at h1 <;> omega
  have z1 : t 2 (c 1) = 0 := by
    have : t 2 (c 1) = t 2 (c 0) ∨ t 2 (c 1) = -t 2 (c 0) := s0.even o2
    omega
  obtain ⟨c, A3⟩ := A2.grow (j := 1) (h.two 2 (by omega)) (h.next 1 (by omega)) fun i hi => by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> assumption
  -- the others
  have : ∀ j, 2 ≤ j → j < m → ∃ c, Stretch N (j + 1) t c := by
    intro j
    induction j with
    | zero => intro h _; omega
    | succ j ih =>
      intro h1 h2
      by_cases e : j = 1
      · subst e; exact ⟨c, A3⟩
      · obtain ⟨c, A⟩ := ih (by omega) (by omega)
        refine A.grow (h.two _ h2) (h.next j (by omega)) (A.zero (k := j) (by omega) (by omega)
          (fun i hi => h.far i (j + 1) (by omega) h2) ?_)
        rw [h.two _ h2]; omega
  obtain ⟨c, A⟩ := this (m - 1) (by omega) (by omega)
  rw [show m - 1 + 1 = m by omega] at A; exact ⟨c, A⟩

/-- Take away a chain of `m` vectors and its `m + 1` coordinates. Row `p` is joined to the end of the chain. -/
theorem strip {N m k p : Nat} {t y : Nat → Nat → Int} (h : Twos N m t) (hm : 4 ≤ m)
    (h0 : ∀ i < k, ∀ j < m, ¬ (i = p ∧ j + 1 = m) → dot N (t j) (y i) = 0)
    (h1 : p < k → dot N (t (m - 1)) (y p) = -1)
    (h2 : ∀ i < k, i ≠ p → dot N (y i) (y i) ≤ m) (h3 : p < k → dot N (y p) (y p) < m) :
    m + 1 ≤ N ∧ ∃ d : Nat → Nat, (∀ i < N - (m + 1), d i < N) ∧ ∀ i < k, ∀ j < k,
      dot N (y i) (y j) = dot (N - (m + 1)) (fun x => y i (d x)) (fun x => y j (d x)) + if i = p ∧ j = p then 1 else 0 := by
  obtain ⟨c, A⟩ := chain_columns h hm
  obtain ⟨hN, d, hd, hs⟩ := split_places (m + 1) c (fun i hi => A.lt (by omega) i (by omega))
    fun i hi j hj => A.inj i (by omega) j (by omega)
  have zero : ∀ i < k, i ≠ p → ∀ x ≤ m, y i (c x) = 0 := fun i hi hp =>
    A.zero (by omega) (Nat.le_refl _) (fun j hj => h0 i hi j hj (by omega)) (h2 i hi hp)
  have zp : p < k → ∀ x < m, y p (c x) = 0 := fun hp x hx =>
    A.zero (k := m - 1) (by omega) (by omega) (fun j hj => h0 p hp j (by omega) (by omega)) (by have := h3 hp; omega) x (by omega)
  refine ⟨hN, d, fun i hi => (hd i hi).1, fun i hi j hj => ?_⟩
  rw [dot, hs, Int.add_comm, dot]; congr 1
  by_cases e : i = p ∧ j = p
  · obtain ⟨rfl, rfl⟩ := e
    rw [if_pos ⟨rfl, rfl⟩, upto, upto_congr (g := fun _ => 0) fun x hx => by rw [zp hi x hx]; rfl, upto_zero]
    have := (A.root (m - 1) (by omega)).odd (h1 hi) (zp hi _ (by omega))
    rw [show m - 1 + 1 = m by omega] at this
    rcases this with e | e <;> rw [e] <;> rfl
  · rw [if_neg e, upto_congr (g := fun _ => 0) fun x hx => ?_, upto_zero]
    by_cases e1 : i = p
    · rw [zero j hj (fun e2 => e ⟨e1, e2⟩) x (by omega), Int.mul_zero]
    · rw [zero i hi e1 x (by omega), Int.zero_mul]

end KnotCert
