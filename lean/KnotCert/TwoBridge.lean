/-!
# No knot in the two families passes the test of Kanenobu and Murakami

`Test p q` is the arithmetic condition of their theorem for a two-bridge knot `p/q` to have
unknotting number one (Proc. AMS 98, 1986). It fails for `(48 n - 17)/48` and `(112 n - 41)/112`,
for every `n ≥ 1`. Only whole numbers appear in this file, and nothing is assumed.
-/

namespace KnotCert

/-- There are coprime `s`, `t` with `2 s t = p ± 1` such that `2 s²` is `± q` or `± 1/q` modulo `p`. -/
def Test (p q : Int) : Prop :=
  ∃ s t : Int, 0 < s ∧ 0 < t ∧ Int.gcd s t = 1 ∧ (2 * (s * t) = p + 1 ∨ 2 * (s * t) = p - 1) ∧
    (p ∣ 2 * (s * s) - q ∨ p ∣ 2 * (s * s) + q ∨ p ∣ 2 * (s * s) * q - 1 ∨ p ∣ 2 * (s * s) * q + 1)

/-- `s` and `t` play the same role, so the smaller one can be taken first. -/
theorem Test.small {p q : Int} (h : Test p q) : ∃ s t : Int, 0 < s ∧ 0 < t ∧ 2 * (s * s) ≤ p + 1 ∧
    (2 * (s * t) = p + 1 ∨ 2 * (s * t) = p - 1) ∧
    (p ∣ 2 * (s * s) - q ∨ p ∣ 2 * (s * s) + q ∨ p ∣ 2 * (s * s) * q - 1 ∨ p ∣ 2 * (s * s) * q + 1) := by
  obtain ⟨s, t, hs, ht, _, h1, h2⟩ := h
  rcases Int.le_total s t with hst | hst
  · have := Int.mul_le_mul_of_nonneg_left hst (Int.le_of_lt hs)
    exact ⟨s, t, hs, ht, by omega, h1, h2⟩
  · have h3 := Int.mul_le_mul_of_nonneg_left hst (Int.le_of_lt ht)
    have h4 : t * s = s * t := Int.mul_comm _ _
    have inv : p ∣ 2 * (s * s) * (2 * (t * t)) - 1 := by
      have : 2 * (s * s) * (2 * (t * t)) = (2 * (s * t)) * (2 * (s * t)) := by grind
      rw [this]
      rcases h1 with h1 | h1 <;> rw [h1]
      · exact ⟨p + 2, by grind⟩
      · exact ⟨p - 2, by grind⟩
    refine ⟨t, s, ht, hs, by omega, by omega, ?_⟩
    obtain ⟨c, hc⟩ := inv
    rcases h2 with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact .inr (.inr (.inl ⟨c - k * (2 * (t * t)), by grind⟩))
    · exact .inr (.inr (.inr ⟨k * (2 * (t * t)) - c, by grind⟩))
    · exact .inl ⟨q * c - k * (2 * (t * t)), by grind⟩
    · exact .inr (.inl ⟨k * (2 * (t * t)) - q * c, by grind⟩)

theorem le_of_mul {s c x : Int} (hc : 0 < c) (h : s * x = c) : s ≤ c :=
  Int.le_of_dvd hc ⟨x, h.symm⟩

theorem small_cases (b : Nat) (P : Int → Bool) (h : ∀ i : Fin (b + 1), P (i.val : Int) = false) {s : Int} (h0 : 0 < s)
    (hb : s ≤ b) : P s = false := by
  have := h ⟨s.toNat, by omega⟩
  rwa [show ((s.toNat : Nat) : Int) = s by omega] at this

theorem square_low {s b : Int} (hs : 0 < s) (hb : 0 < b) (h : s * s < b * b) : s < b := by
  rcases Int.lt_or_le s b with h1 | h1
  · exact h1
  · have := Int.mul_le_mul h1 h1 (Int.le_of_lt hb) (Int.le_of_lt hs); omega

theorem no_test_P {n : Int} (hn : 1 ≤ n) : ¬ Test (48 * n - 17) 48 := by
  intro h
  obtain ⟨s, t, hs, ht, hle, h1, h2⟩ := h.small
  have h31 : 31 ≤ 48 * n - 17 := by omega
  have sq : 0 < s * s := Int.mul_pos hs hs
  have big : ∀ k : Int, ∀ m : Int, m ≤ k → m * (48 * n - 17) ≤ (48 * n - 17) * k := fun k m hk => by
    have := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ 48 * n - 17 by omega); rwa [Int.mul_comm m]
  have low : ∀ k : Int, ∀ m : Int, k ≤ m → (48 * n - 17) * k ≤ m * (48 * n - 17) := fun k m hk => by
    have := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ 48 * n - 17 by omega); rwa [Int.mul_comm m]
  -- the squares that matter
  have s24 : s * s ≠ 24 := fun h => by
    have : s < 5 := square_low hs (by decide) (by omega)
    have := small_cases 4 (fun s => s * s == 24) (by decide) hs (by omega); simp [h] at this
  have first : n = 1 → s ≤ 4 := fun h => by
    have := square_low (b := 5) hs (by decide) (by omega); omega
  rcases h2 with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
  · have k1 : k < 1 := Int.not_le.mp fun h => by have := big k 1 h; omega
    rcases Int.lt_or_le k 0 with h | h
    · have := low k (-1) (by omega)
      have h3 : n = 1 := by omega
      have hc := small_cases 4 (fun s => (2 * (s * s) - 48) % 31 == 0) (by decide) hs (first h3)
      subst h3
      have h4 : (2 * (s * s) - 48) % 31 = 0 := by omega
      exact beq_eq_false_iff_ne.mp hc h4
    · have : k = 0 := by omega
      subst this; omega
  · have k0 : 0 < k := Int.not_le.mp fun h => by have := low k 0 h; omega
    rcases Int.lt_or_le 1 k with h | h
    · have := big k 2 h
      have h3 : n = 1 := by omega
      have hc := small_cases 4 (fun s => (2 * (s * s) + 48) % 31 == 0) (by decide) hs (first h3)
      subst h3
      have h4 : (2 * (s * s) + 48) % 31 = 0 := by omega
      exact beq_eq_false_iff_ne.mp hc h4
    · have : k = 1 := by omega
      subst this; omega
  · have k0 : 0 < k := Int.not_le.mp fun h => by have := low k 0 h; omega
    have k1 : k < 50 := Int.not_le.mp fun h => by have := big k 50 h; omega
    have e : (48 * n - 17) * k = 48 * (n * k) - 17 * k := by grind
    have : k = 17 := by omega
    subst this
    have h5 : 2 * (s * s) = 17 * n - 6 := by omega
    have h6 : (2 * (s * s) + 6) % 17 = 0 := by omega
    rcases h1 with h1 | h1
    · have := le_of_mul (s := s) (c := 8) (x := 17 * t - 48 * s) (by decide) (by
        have : s * (17 * t - 48 * s) = 17 * (s * t) - 48 * (s * s) := by grind
        omega)
      have := small_cases 9 (fun s => (2 * (s * s) + 6) % 17 == 0) (by decide) hs (by omega); simp [h6] at this
    · have := le_of_mul (s := s) (c := 9) (x := 48 * s - 17 * t) (by decide) (by
        have : s * (48 * s - 17 * t) = 48 * (s * s) - 17 * (s * t) := by grind
        omega)
      have := small_cases 9 (fun s => (2 * (s * s) + 6) % 17 == 0) (by decide) hs (by omega); simp [h6] at this
  · have k0 : 0 < k := Int.not_le.mp fun h => by have := low k 0 h; omega
    have k1 : k < 50 := Int.not_le.mp fun h => by have := big k 50 h; omega
    have e : (48 * n - 17) * k = 48 * (n * k) - 17 * k := by grind
    have : k = 31 := by omega
    subst this
    have h5 : 2 * (s * s) = 31 * n - 11 := by omega
    rcases h1 with h1 | h1
    · obtain ⟨x, hx, h6⟩ : ∃ x, s * x = 16 ∧ x = 31 * t - 48 * s := ⟨_, by
        have : s * (31 * t - 48 * s) = 31 * (s * t) - 48 * (s * s) := by grind
        omega, rfl⟩
      have := le_of_mul (by decide) hx
      have h7 : 16 % s = 0 := Int.emod_eq_zero_of_dvd ⟨x, hx.symm⟩
      have h8 : (2 * (s * s) + 11) % 31 = 0 := by omega
      have := small_cases 16 (fun s => 16 % s == 0 && (2 * (s * s) + 11) % 31 == 0) (by decide) hs (by omega)
      simp [h7, h8] at this
    · obtain ⟨x, hx, h6⟩ : ∃ x, s * x = 15 ∧ x = 48 * s - 31 * t := ⟨_, by
        have : s * (48 * s - 31 * t) = 48 * (s * s) - 31 * (s * t) := by grind
        omega, rfl⟩
      have := le_of_mul (by decide) hx
      have h7 : 15 % s = 0 := Int.emod_eq_zero_of_dvd ⟨x, hx.symm⟩
      have h8 : (2 * (s * s) + 11) % 31 = 0 := by omega
      have := small_cases 15 (fun s => 15 % s == 0 && (2 * (s * s) + 11) % 31 == 0) (by decide) hs (by omega)
      simp [h7, h8] at this

theorem no_test_Q {n : Int} (hn : 1 ≤ n) : ¬ Test (112 * n - 41) 112 := by
  intro h
  obtain ⟨s, t, hs, ht, hle, h1, h2⟩ := h.small
  have sq : 0 < s * s := Int.mul_pos hs hs
  have big : ∀ k : Int, ∀ m : Int, m ≤ k → m * (112 * n - 41) ≤ (112 * n - 41) * k := fun k m hk => by
    have := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ 112 * n - 41 by omega); rwa [Int.mul_comm m]
  have low : ∀ k : Int, ∀ m : Int, k ≤ m → (112 * n - 41) * k ≤ m * (112 * n - 41) := fun k m hk => by
    have := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ 112 * n - 41 by omega); rwa [Int.mul_comm m]
  have s56 : s * s ≠ 56 := fun h => by
    have : s < 8 := square_low hs (by decide) (by omega)
    have := small_cases 7 (fun s => s * s == 56) (by decide) hs (by omega); simp [h] at this
  have first : n = 1 → s ≤ 6 := fun h => by
    have := square_low (b := 7) hs (by decide) (by omega); omega
  have finish : ∀ (c m r x : Int), 0 < c → c ≤ 36 → s * x = c → (2 * (s * s) + r) % m = 0 →
      (∀ i : Fin 37, (fun s : Int => c % s == 0 && (2 * (s * s) + r) % m == 0) (i.val : Int) = false) → False := by
    intro c m r x h0 hc hx h8 hall
    have := le_of_mul h0 hx
    have h7 : c % s = 0 := Int.emod_eq_zero_of_dvd ⟨x, hx.symm⟩
    have := small_cases 36 (fun s : Int => c % s == 0 && (2 * (s * s) + r) % m == 0) hall hs (by omega)
    simp [h7, h8] at this
  rcases h2 with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
  · have k1 : k < 1 := Int.not_le.mp fun h => by have := big k 1 h; omega
    rcases Int.lt_or_le k 0 with h | h
    · have := low k (-1) (by omega)
      have h3 : n = 1 := by omega
      have hc := small_cases 6 (fun s => (2 * (s * s) - 112) % 71 == 0) (by decide) hs (first h3)
      subst h3
      have h4 : (2 * (s * s) - 112) % 71 = 0 := by omega
      exact beq_eq_false_iff_ne.mp hc h4
    · have : k = 0 := by omega
      subst this; omega
  · have k0 : 0 < k := Int.not_le.mp fun h => by have := low k 0 h; omega
    rcases Int.lt_or_le 1 k with h | h
    · have := big k 2 h
      have h3 : n = 1 := by omega
      have hc := small_cases 6 (fun s => (2 * (s * s) + 112) % 71 == 0) (by decide) hs (first h3)
      subst h3
      have h4 : (2 * (s * s) + 112) % 71 = 0 := by omega
      exact beq_eq_false_iff_ne.mp hc h4
    · have : k = 1 := by omega
      subst this; omega
  · have k0 : 0 < k := Int.not_le.mp fun h => by have := low k 0 h; omega
    have k1 : k < 114 := Int.not_le.mp fun h => by have := big k 114 h; omega
    have e : (112 * n - 41) * k = 112 * (n * k) - 41 * k := by grind
    have : k = 41 := by omega
    subst this
    have h5 : 2 * (s * s) = 41 * n - 15 := by omega
    rcases h1 with h1 | h1
    · refine finish 20 41 15 (41 * t - 112 * s) (by decide) (by decide) ?_ (by omega) (by decide)
      have : s * (41 * t - 112 * s) = 41 * (s * t) - 112 * (s * s) := by grind
      omega
    · refine finish 21 41 15 (112 * s - 41 * t) (by decide) (by decide) ?_ (by omega) (by decide)
      have : s * (112 * s - 41 * t) = 112 * (s * s) - 41 * (s * t) := by grind
      omega
  · have k0 : 0 < k := Int.not_le.mp fun h => by have := low k 0 h; omega
    have k1 : k < 114 := Int.not_le.mp fun h => by have := big k 114 h; omega
    have e : (112 * n - 41) * k = 112 * (n * k) - 41 * k := by grind
    have : k = 71 := by omega
    subst this
    have h5 : 2 * (s * s) = 71 * n - 26 := by omega
    rcases h1 with h1 | h1
    · refine finish 36 71 26 (71 * t - 112 * s) (by decide) (by decide) ?_ (by omega) (by decide)
      have : s * (71 * t - 112 * s) = 71 * (s * t) - 112 * (s * s) := by grind
      omega
    · refine finish 35 71 26 (112 * s - 71 * t) (by decide) (by decide) ?_ (by omega) (by decide)
      have : s * (112 * s - 71 * t) = 112 * (s * s) - 71 * (s * t) := by grind
      omega

end KnotCert
