import KnotCert.Forms

/-! # How the signature changes when a square or a hyperbolic plane splits off -/

namespace KnotCert

def Form.neg (F : Form) : Form where
  val x y := -F.val x y
  lin x r y z := by rw [F.lin]; grind
  symm x y := by rw [F.symm]

/-- `F` on `V` has `a` more positive and `b` more negative directions than `F'` on `V'`. -/
structure Exceeds (V : Vec → Prop) (F : Form) (V' : Vec → Prop) (F' : Form) (a b : Nat) : Prop where
  pos : ∀ k, Pos V F (k + a) ↔ Pos V' F' k
  neg : ∀ k, Pos V F.neg (k + b) ↔ Pos V' F'.neg k

variable {V V' : Vec → Prop} {F F' : Form}

theorem exceeds_same (hV : Closed V) (hV' : Closed V') {f g : Vec → Vec}
    (hf : Linear f) (hg : Linear g)
    (h : ∀ x, V x → V' (f x) ∧ F'.val (f x) (f x) = F.val x x)
    (h' : ∀ x, V' x → V (g x) ∧ F.val (g x) (g x) = F'.val x x) : Exceeds V F V' F' 0 0 where
  pos k := ⟨Pos.mono k hV hV' hf (fun x hx => (h x hx).1) (fun x hx => by have := h x hx; grind),
    Pos.mono k hV' hV hg (fun x hx => (h' x hx).1) (fun x hx => by have := h' x hx; grind)⟩
  neg k := ⟨Pos.mono k hV hV' hf (fun x hx => (h x hx).1)
      (fun x hx => by have := h x hx; simp only [Form.neg]; grind),
    Pos.mono k hV' hV hg (fun x hx => (h' x hx).1)
      (fun x hx => by have := h' x hx; simp only [Form.neg]; grind)⟩

theorem square_nonneg (t : Rat) : 0 ≤ t * t := by
  rcases Rat.le_total (a := 0) (b := t) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -t) (b := -t) (by grind) (by grind); grind

/-- `F` is `F'` plus the square of `l`, which has a pure direction `z`. -/
theorem split_square (hV : Closed V) (hV' : Closed V') {f g : Vec → Vec} {l : Vec → Rat} {z : Vec}
    (hf : Linear f) (hg : Linear g) (hl : Functional l)
    (h : ∀ x, V x → V' (f x) ∧ F.val x x = F'.val (f x) (f x) + l x * l x)
    (h' : ∀ x, V' x → V (g x) ∧ F.val (g x) (g x) = F'.val x x ∧ F.val (g x) z = 0)
    (hz : V z) (hzz : 0 < F.val z z) : Exceeds V F V' F' 1 0 where
  pos k := ⟨fun hp => Pos.mono k (hV.kernel hl) hV' hf (fun x hx => (h x hx.1).1)
      (fun x hx => by have := (h x hx.1).2; rw [hx.2] at this; grind) (Pos.kernel k hV hl hp),
    fun hp => ⟨z, hz, hzz, Pos.mono k hV' (hV.perp F z) hg
      (fun x hx => ⟨(h' x hx).1, (h' x hx).2.2⟩) (fun x hx => by have := (h' x hx).2.1; grind) hp⟩⟩
  neg k := ⟨Pos.mono k hV hV' hf (fun x hx => (h x hx).1)
      (fun x hx => by
        have := (h x hx).2; have := square_nonneg (l x); simp only [Form.neg]; grind),
    Pos.mono k hV' hV hg (fun x hx => (h' x hx).1)
      (fun x hx => by have := (h' x hx).2.1; simp only [Form.neg]; grind)⟩

theorem Form.neg_neg (F : Form) : F.neg.neg = F := by
  cases F; simp [Form.neg]

theorem Exceeds.flip {a b : Nat} (h : Exceeds V F.neg V' F'.neg a b) : Exceeds V F V' F' b a where
  pos := by have := h.neg; simpa only [Form.neg_neg] using this
  neg := h.pos

private theorem hyperbolic_pos (hV : Closed V) (hV' : Closed V') {g : Vec → Vec}
    {u : Vec → Rat} {z t : Vec} {c : Rat} (hg : Linear g) (hu : Functional u) (hc : c ≠ 0)
    (h : ∀ x, V x → u x = 0 → V' x ∧ F.val x x = F'.val x x)
    (h' : ∀ x, V' x → V (g x) ∧ F.val (g x) (g x) = F'.val x x ∧ u (g x) = 0)
    (hz : V z) (hzz : F.val z z = 0) (hzu : ∀ x, V x → F.val x z = c * u x)
    (ht : V t) (hut : u t ≠ 0) (k : Nat) : Pos V F (k + 1) ↔ Pos V' F' k := by
  constructor
  · intro hp
    exact Pos.congr (hV.kernel hu) hV' (fun x hx => ⟨(h x hx.1 hx.2).1, by
      have := (h x hx.1 hx.2).2; grind⟩) (Pos.kernel k hV hu hp)
  · intro hp
    have hcu : c * u t ≠ 0 := by
      intro h0; rcases Rat.mul_eq_zero.mp h0 with h | h <;> contradiction
    let r : Rat := (1 - F.val t t) / (2 * (c * u t))
    let v := axpy t r z
    have hv : V v := hV _ _ _ ht hz
    have hvv : F.val v v = 1 := by
      show F.val (axpy t r z) (axpy t r z) = 1
      rw [F.sq, hzz, hzu t ht]
      show F.val t t + 2 * ((1 - F.val t t) / (2 * (c * u t))) * (c * u t) + _ = 1
      grind
    have hzv : F.val z v = c * u t := by
      show F.val z (axpy t r z) = _
      rw [F.lin', hzz, F.symm z t, hzu t ht]; grind
    refine ⟨v, hv, by rw [hvv]; decide, ?_⟩
    refine Pos.mono k (f := fun y => axpy (g y) (-(F.val (g y) v) / (c * u t)) z)
      hV' (hV.perp F v) ?_ ?_ ?_ hp
    · intro x r y; funext n; simp only [hg x r y, F.lin, axpy]; grind
    · intro x hx
      refine ⟨hV _ _ _ (h' x hx).1 hz, ?_⟩
      rw [F.lin, hzv]; grind
    · intro x hx
      rw [F.sq, hzz, hzu _ (h' x hx).1, (h' x hx).2.2, (h' x hx).2.1]; grind

/-- `F` differs from `F'` by a hyperbolic plane, or not at all if `u` vanishes on `V`. -/
theorem split_plane (hV : Closed V) (hV' : Closed V') {g : Vec → Vec} {u : Vec → Rat} {z : Vec}
    {c : Rat} (hg : Linear g) (hu : Functional u) (hc : c ≠ 0)
    (h : ∀ x, V x → u x = 0 → V' x ∧ F.val x x = F'.val x x)
    (h' : ∀ x, V' x → V (g x) ∧ F.val (g x) (g x) = F'.val x x ∧ u (g x) = 0)
    (hz : V z) (hzz : F.val z z = 0) (hzu : ∀ x, V x → F.val x z = c * u x) :
    ∃ a, Exceeds V F V' F' a a := by
  by_cases ht : ∃ t, V t ∧ u t ≠ 0
  · obtain ⟨t, ht, hut⟩ := ht
    refine ⟨1, hyperbolic_pos hV hV' hg hu hc h h' hz hzz hzu ht hut, ?_⟩
    refine hyperbolic_pos (c := -c) (z := z) hV hV' hg hu (by grind) ?_ ?_ hz ?_ ?_ ht hut
    · intro x hx hx0; have := h x hx hx0; simp only [Form.neg]; grind
    · intro x hx; have := h' x hx; simp only [Form.neg]; grind
    · simp only [Form.neg]; grind
    · intro x hx; have := hzu x hx; simp only [Form.neg]; grind
  · have h0 : ∀ x, V x → u x = 0 := fun x hx => Classical.byContradiction fun hn => ht ⟨x, hx, hn⟩
    exact ⟨0, exceeds_same hV hV' Linear.id hg
      (fun x hx => ⟨(h x hx (h0 x hx)).1, (h x hx (h0 x hx)).2.symm⟩)
      (fun x hx => ⟨(h' x hx).1, (h' x hx).2.1⟩)⟩

/-! ## The signature as a number -/

/-- `p` is the largest number for which `P` holds, in the sense we need. -/
def Top (P : Nat → Prop) (p : Nat) : Prop := P p ∧ ∀ k, P k → k ≤ p

theorem exists_top {P : Nat → Prop} {n p₀ : Nat} (h₀ : P p₀) (h : ∀ k, P k → k ≤ n) :
    ∃ p, Top P p ∧ p₀ ≤ p := by
  suffices ∀ m p₀, P p₀ → n - p₀ = m → ∃ p, Top P p ∧ p₀ ≤ p from this _ p₀ h₀ rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro p₀ h₀ hm
    by_cases hk : ∃ k, P k ∧ p₀ < k
    · obtain ⟨k, hk, hlt⟩ := hk
      have := h k hk
      obtain ⟨p, hp, hle⟩ := ih (n - k) (by omega) k hk rfl
      exact ⟨p, hp, by omega⟩
    · exact ⟨p₀, ⟨h₀, fun k hk' => Classical.byContradiction fun hn => hk ⟨k, hk', by omega⟩⟩,
        Nat.le_refl _⟩

theorem Top.shift {P P' : Nat → Prop} {a p : Nat} (h : ∀ k, P (k + a) ↔ P' k) (h0 : P' 0)
    (hp : Top P p) : a ≤ p ∧ Top P' (p - a) := by
  have ha : a ≤ p := hp.2 a (by simpa using (h 0).mpr h0)
  refine ⟨ha, (h _).mp (by rw [Nat.sub_add_cancel ha]; exact hp.1), fun k hk => ?_⟩
  have := hp.2 _ ((h k).mpr hk); omega

theorem Top.unshift {P P' : Nat → Prop} {a p : Nat} (h : ∀ k, P (k + a) ↔ P' k)
    (hp : Top P' p) : Top P (p + a) := by
  refine ⟨(h _).mpr hp.1, fun k hk => ?_⟩
  by_cases hle : a ≤ k
  · have := hp.2 (k - a) ((h _).mp (by rwa [Nat.sub_add_cancel hle])); omega
  · omega

/-- `s` is the signature of `F` on `V`. -/
def HasSig (V : Vec → Prop) (F : Form) (s : Int) : Prop :=
  ∃ p q : Nat, Top (Pos V F) p ∧ Top (Pos V F.neg) q ∧ s = p - q

theorem Exceeds.hasSig {a b : Nat} (h : Exceeds V F V' F' a b) {s : Int} :
    HasSig V F s ↔ HasSig V' F' (s - a + b) := by
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    have h1 := hp.shift h.pos trivial
    have h2 := hq.shift h.neg trivial
    exact ⟨_, _, h1.2, h2.2, by omega⟩
  · rintro ⟨p, q, hp, hq, hs⟩
    exact ⟨_, _, hp.unshift h.pos, hq.unshift h.neg, by omega⟩

end KnotCert
