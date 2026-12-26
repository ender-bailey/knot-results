import KnotCert.Fill
import KnotCert.StepLaw
import KnotCert.Chio

/-!
# The determinant of the unknot

`unknot_det`: whatever diagram of the unknot is drawn, its reduced Goeritz matrix has determinant 1 or -1. If a prime divided the
determinant, the matrix would kill some vector modulo that prime (`kernel`), and `killed_even` says that such a vector is constant.
-/

namespace KnotCert

/-! ## A vector killed modulo a prime -/

def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem Prime.split {p : Nat} (h : Prime p) {a b : Int} (hd : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  rw [Int.ofNat_dvd_left, Int.natAbs_mul] at hd
  rw [Int.ofNat_dvd_left, Int.ofNat_dvd_left]
  rcases h.2 _ (Nat.gcd_dvd_left p a.natAbs) with h1 | h1
  · exact .inr (Nat.Coprime.dvd_of_dvd_mul_left h1 hd)
  · exact .inl (h1 ▸ Nat.gcd_dvd_right p a.natAbs)

theorem Prime.pow {p : Nat} (h : Prime p) {a : Int} : ∀ {n : Nat}, (p : Int) ∣ a ^ n → (p : Int) ∣ a
  | 0, hd => by
    have h1 := h.1
    rw [Int.pow_zero, Int.ofNat_dvd_left] at hd
    have := Nat.le_of_dvd (by decide) hd
    simp at this; omega
  | n + 1, hd => by
    rw [Int.pow_succ] at hd
    rcases h.split hd with h1 | h1
    · exact h.pow h1
    · exact h1

theorem prime_divisor : ∀ (m n : Nat), n ≤ m → n ≠ 1 → ∃ p, Prime p ∧ p ∣ n := by
  intro m
  induction m with
  | zero => intro n hn _; exact ⟨2, ⟨by omega, fun d hd => by have := Nat.le_of_dvd (by omega) hd; have : d ≠ 0 := by rintro rfl; simp at hd
                                                              omega⟩, by simp [show n = 0 by omega]⟩
  | succ m ih =>
    intro n hn h1
    by_cases h0 : n = 0
    · exact ih n (by omega) h1
    by_cases hp : Prime n
    · exact ⟨n, hp, Nat.dvd_refl _⟩
    · have : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := Classical.byContradiction fun hc => hp ⟨by omega, fun d hd => by
        by_cases e : d = 1
        · exact .inl e
        · by_cases e' : d = n
          · exact .inr e'
          · exact absurd ⟨d, hd, e, e'⟩ hc⟩
      obtain ⟨d, hd, e, e'⟩ := this
      have := Nat.le_of_dvd (by omega) hd
      obtain ⟨p, h2, h3⟩ := ih d (by omega) e
      exact ⟨p, h2, Nat.dvd_trans h3 hd⟩

theorem det_exchange' {n r s : Nat} (hr : r < n) (hs : s < n) (h : r ≠ s) (M : Matrix) (p q : Nat → Int) :
    det n (withRow (withRow M r p) s q) = -det n (withRow (withRow M r q) s p) := by
  have same : ∀ v, det n (withRow (withRow M r v) s v) = 0 := fun v =>
    det_repeat hr hs h fun j _ => by simp [withRow, h]
  have h1 := same fun j => p j + 1 * q j
  rw [det_row hs, withRow_comm _ h, det_row hr, withRow_comm _ h _ q, det_row hr] at h1
  rw [← withRow_comm _ h, ← withRow_comm _ h, ← withRow_comm _ h, ← withRow_comm _ h, same, same] at h1
  grind

theorem dvd_sumTo {k : Int} {n : Nat} {g : Nat → Int} (h : ∀ i < n, k ∣ g i) : k ∣ sumTo n g := by
  induction n with
  | zero => exact Int.dvd_zero _
  | succ n ih => exact Int.dvd_add (ih fun i hi => h i (by omega)) (h n (by omega))

/-- If a prime divides the determinant, the matrix kills a vector modulo the prime. -/
theorem kernel {p : Nat} (hp : Prime p) : ∀ {n : Nat} {M : Matrix}, (p : Int) ∣ det n M →
    ∃ z : Nat → Int, (∃ j < n, ¬ (p : Int) ∣ z j) ∧ ∀ i < n, (p : Int) ∣ sumTo n fun j => M i j * z j
  | 0, M, h => absurd (hp.pow (a := 1) (n := 1) (by simpa [det] using h)) fun h => by
      have := hp.pow (a := 0) (n := 0) (by simpa using h)
      have h1 := hp.1
      rw [Int.ofNat_dvd_left] at h
      have := Nat.le_of_dvd (by decide) h
      simp at this; omega
  | n + 1, M, h => by
    -- first with an entry at the top that the prime does not divide
    have top : ∀ N : Matrix, ¬ (p : Int) ∣ N 0 0 → (p : Int) ∣ det (n + 1) N →
        ∃ z : Nat → Int, (∃ j < n + 1, ¬ (p : Int) ∣ z j) ∧ ∀ i < n + 1, (p : Int) ∣ sumTo (n + 1) fun j => N i j * z j := by
      intro N h0 hd
      have key := det_cleared n N n (Nat.le_refl _)
      rw [det_first fun i hi => by simp only [cleared]; rw [if_pos (by omega)]; grind] at key
      have h00 : cleared N n 0 0 = N 0 0 := by simp only [cleared]; rw [if_neg (by omega)]
      rw [h00] at key
      have h1 : (p : Int) ∣ N 0 0 * det n (minor (cleared N n) 0) := by rw [key]; exact Int.dvd_mul_of_dvd_right hd
      obtain ⟨z, ⟨j, hj, hz⟩, hk⟩ := kernel hp ((hp.split h1).resolve_left h0)
      let s := sumTo n fun j => N 0 (j + 1) * z j
      have hs : ∀ i, sumTo (n + 1) (fun j => N i j * (match j with | 0 => -s | j + 1 => N 0 0 * z j)) =
          N i 0 * -s + N 0 0 * sumTo n fun j => N i (j + 1) * z j := by
        intro i
        rw [sumTo_front, ← sumTo_mul]
        congr 1
        exact sumTo_congr fun j _ => by grind
      refine ⟨fun j => match j with | 0 => -s | j + 1 => N 0 0 * z j, ⟨j + 1, by omega, fun h => ?_⟩, fun i hi => ?_⟩
      · exact (hp.split h).elim h0 hz
      · rw [hs]
        cases i with
        | zero => exact ⟨0, by simp only [s]; grind⟩
        | succ i =>
          have := hk i (by omega)
          have e : (sumTo n fun j => minor (cleared N n) 0 i j * z j) =
              N (i + 1) 0 * -s + N 0 0 * sumTo n fun j => N (i + 1) (j + 1) * z j := by
            rw [show N (i + 1) 0 * -s = -N (i + 1) 0 * s by grind, ← sumTo_mul, ← sumTo_mul, ← sumTo_add]
            refine sumTo_congr fun j _ => ?_
            simp only [minor, skip, Nat.not_lt_zero, if_false, cleared]
            rw [if_pos (by omega)]; grind
          rwa [e] at this
    by_cases h0 : ∀ i < n + 1, (p : Int) ∣ M i 0
    · refine ⟨fun j => if j = 0 then 1 else 0, ⟨0, by omega, fun h => ?_⟩, fun i hi => dvd_sumTo fun j _ => ?_⟩
      · have h1 := hp.1
        dsimp only at h; rw [if_pos rfl, Int.ofNat_dvd_left] at h
        have := Nat.le_of_dvd (by decide) h
        simp at this; omega
      · dsimp only; split
        · next e => rw [e, Int.mul_one]; exact h0 i hi
        · simp
    · have : ∃ r, r < n + 1 ∧ ¬ (p : Int) ∣ M r 0 := Classical.byContradiction fun hc => h0 fun i hi =>
        Classical.byContradiction fun h => hc ⟨i, hi, h⟩
      obtain ⟨r, hr, hr0⟩ := this
      by_cases e : r = 0
      · subst e; exact top M hr0 h
      · -- exchange the rows
        have hx := det_exchange' (n := n + 1) (r := 0) (s := r) (by omega) hr (Ne.symm e) M (M 0) (M r)
        rw [withRow_self, withRow_self] at hx
        obtain ⟨z, hz, hk⟩ := top (withRow (withRow M 0 (M r)) r (M 0)) (by simp [withRow, Ne.symm e, hr0]) (by
          have : det (n + 1) (withRow (withRow M 0 (M r)) r (M 0)) = -det (n + 1) M := by omega
          rw [this]; exact Int.dvd_neg.mpr h)
        refine ⟨z, hz, fun i hi => ?_⟩
        by_cases h1 : i = 0
        · have := hk r hr; subst h1; simpa [withRow] using this
        · by_cases h2 : i = r
          · have := hk 0 (by omega); subst h2; simpa [withRow, Ne.symm h1] using this
          · have := hk i hi; simpa [withRow, h1, h2] using this

/-! ## The form and the matrix -/

theorem zform_sum (A : List Coloured) (x : Nat → Int) (c : Nat → Int) (v : Nat → Nat → Int) (n : Nat) :
    zform A x (fun e => sumTo n fun i => c i * v i e) = sumTo n fun i => c i * zform A x (v i) := by
  induction A with
  | nil => simp only [zform]; exact (sumTo_zero fun _ _ => by simp).symm
  | cons C A ih =>
    simp only [zform, ih]
    have : ∀ n, C.sign * ((x C.a - x C.c) * ((sumTo n fun i => c i * v i C.a) - sumTo n fun i => c i * v i C.c)) +
        (sumTo n fun i => c i * zform A x (v i)) =
        sumTo n fun i => c i * (C.sign * ((x C.a - x C.c) * (v i C.a - v i C.c)) + zform A x (v i)) := by
      intro n
      induction n with
      | zero => simp [sumTo]
      | succ n ih => simp only [sumTo]; rw [← ih]; grind
    exact this n

theorem zform_shift (A : List Coloured) (x y : Nat → Int) (k : Int) : zform A x (fun e => y e + k) = zform A x y := by
  induction A with
  | nil => rfl
  | cons C A ih => simp only [zform, ih]; grind

/-- A function of the region is a combination of the regions 1, ..., `n`, up to a constant. -/
theorem by_regions {f : Nat → Nat} (Y : Nat → Int) {n e : Nat} (h : f e ≤ n) :
    (sumTo n fun i => (Y (i + 1) - Y 0) * region f i e) + Y 0 = Y (f e) := by
  have : ∀ m, (sumTo m fun i => (Y (i + 1) - Y 0) * region f i e) = if 1 ≤ f e ∧ f e ≤ m then Y (f e) - Y 0 else 0 := by
    intro m
    induction m with
    | zero => rw [if_neg (by omega)]; rfl
    | succ m ih =>
      have e1 : region f m e = if f e = m + 1 then 1 else 0 := rfl
      simp only [sumTo]; rw [ih, e1]
      by_cases h1 : f e = m + 1
      · rw [if_neg (by omega), if_pos h1, if_pos (by omega), h1]; simp
      · rw [if_neg h1]
        by_cases h2 : 1 ≤ f e ∧ f e ≤ m
        · rw [if_pos h2, if_pos (by omega)]; simp
        · rw [if_neg h2, if_neg (by omega)]; simp
  rw [this]
  by_cases h0 : f e = 0
  · rw [if_neg (by omega), h0]; simp
  · rw [if_pos (by omega)]; omega

/-- The form in terms of the matrix. -/
theorem zform_matrix {A : List Coloured} {f : Nat → Nat} {n : Nat} (hA : Regions A f n) (X Y : Nat → Int) :
    zform A (fun e => X (f e)) (fun e => Y (f e)) =
      sumTo n fun i => (Y (i + 1) - Y 0) * sumTo n fun j => reduced A f i j * (X (j + 1) - X 0) := by
  have co : ∀ Z : Nat → Int, ∀ C ∈ A, Z (f C.a) = (sumTo n fun i => (Z (i + 1) - Z 0) * region f i C.a) + Z 0 ∧
      Z (f C.c) = (sumTo n fun i => (Z (i + 1) - Z 0) * region f i C.c) + Z 0 := fun Z C hC =>
    ⟨(by_regions Z (hA.small C hC).1).symm, (by_regions Z (hA.small C hC).2).symm⟩
  rw [zform_congr (x' := fun e => X (f e)) (y' := fun e => (sumTo n fun i => (Y (i + 1) - Y 0) * region f i e) + Y 0)
    (fun _ _ => ⟨rfl, rfl⟩) (co Y), zform_shift, zform_sum]
  refine sumTo_congr fun i _ => ?_
  congr 1
  rw [zform_symm, zform_congr (x' := region f i) (y' := fun e => (sumTo n fun i => (X (i + 1) - X 0) * region f i e) + X 0)
    (fun _ _ => ⟨rfl, rfl⟩) (co X), zform_shift, zform_sum]
  exact sumTo_congr fun j _ => by simp only [reduced]; grind

/-! ## Numbers modulo `p` -/

section
variable {p : Nat} [NeZero p]

/-- The rest modulo `p`. -/
def rest (p : Nat) [NeZero p] (a : Int) : Fin p := Lean.Grind.Ring.intCast.intCast a

theorem rest_add (a b : Int) : rest p (a + b) = rest p a + rest p b := Lean.Grind.Ring.intCast_add a b
theorem rest_mul (a b : Int) : rest p (a * b) = rest p a * rest p b := Lean.Grind.Ring.intCast_mul a b
theorem rest_sub (a b : Int) : rest p (a - b) = rest p a - rest p b := Lean.Grind.Ring.intCast_sub a b

theorem rest_zero (a : Int) : rest p a = 0 ↔ (p : Int) ∣ a := by
  have := Lean.Grind.IsCharP.intCast_eq_zero_iff (α := Fin p) p a
  exact this.trans (Int.dvd_iff_emod_eq_zero ..).symm

theorem rest_val (a : Fin p) : rest p (a.val : Int) = a := by
  have h : rest p (a.val : Int) = Lean.Grind.Semiring.natCast.natCast a.val := Lean.Grind.Ring.intCast_natCast _
  rw [h]
  exact Fin.ext (Nat.mod_eq_of_lt a.isLt)

theorem pairing_rest (A : List Coloured) (x y : Nat → Int) :
    pairing A (fun e => rest p (x e)) (fun e => rest p (y e)) = rest p (zform A x y) := by
  induction A with
  | nil => simp only [pairing, zform]; exact ((rest_zero 0).mpr (Int.dvd_zero _)).symm
  | cons C A ih =>
    simp only [pairing, zform, ih, rest_add, rest_mul, rest_sub]
    have : C.eps (Fin p) = rest p C.sign := by
      have h1 : rest p 1 = 1 := Lean.Grind.Ring.intCast_one
      have h2 : rest p (-1) = -1 := (Lean.Grind.Ring.intCast_neg 1).trans (congrArg _ h1)
      simp only [Coloured.eps, Coloured.sign]
      split <;> simp_all
    rw [this]
end

theorem pairing_congr {α : Type} [Lean.Grind.CommRing α] {A : List Coloured} {x y y' : Nat → α}
    (h : ∀ C ∈ A, ∀ e ∈ [C.a, C.c], y e = y' e) : pairing A x y = pairing A x y' := by
  induction A with
  | nil => rfl
  | cons C A ih =>
    simp only [pairing]
    rw [ih fun D hD => h D (by simp [hD]), h C (by simp) C.a (by simp), h C (by simp) C.c (by simp)]

/-- **The reduced Goeritz matrix of any diagram of the unknot has determinant 1 or -1.** -/
theorem unknot_det {d : Diagram} {A : List Coloured} {f : Nat → Nat} {n : Nat} (h : Unknots d 0) (hA : Plain A d) (hc : Coherent A)
    (hf : Regions A f n) : goeritzDet A f n = 1 ∨ goeritzDet A f n = -1 := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨p, hp, hd⟩ := prime_divisor _ (goeritzDet A f n).natAbs (Nat.le_refl _) (by omega)
  obtain ⟨z, ⟨j, hj, hz⟩, hk⟩ := kernel hp (Int.ofNat_dvd_left.mpr hd)
  have hp1 := hp.1
  have : NeZero p := ⟨by omega⟩
  let X : Nat → Int := fun i => match i with | 0 => 0 | i + 1 => z i
  have flatOf : ∀ {β : Type} (Z : Nat → β), ∀ C ∈ A, if C.white then Z (f C.a) = Z (f C.b) ∧ Z (f C.c) = Z (f C.d) else
      Z (f C.b) = Z (f C.c) ∧ Z (f C.d) = Z (f C.a) := fun Z C hC => by
    have := hf.flat C hC
    split <;> rename_i hw <;> simp only [hw, if_true, if_false, Bool.false_eq_true] at this <;> exact ⟨by rw [this.1], by rw [this.2]⟩
  have killed : Killed A fun e => rest p (X (f e)) := by
    refine ⟨fun C hC => flatOf (fun i => rest p (X i)) C hC, fun y hy => ?_⟩
    -- `y` is a function of the region too
    have pick : ∀ i, ∃ m : Nat, ∀ C ∈ A, ∀ e ∈ [C.a, C.c], f e = i → (y e).val = m := fun i => by
      by_cases hi : ∃ C ∈ A, ∃ e ∈ [C.a, C.c], f e = i
      · obtain ⟨C, hC, e, he, hi⟩ := hi
        refine ⟨(y e).val, fun D hD e' he' hi' => ?_⟩
        refine hf.apart (fun e => (y e).val) (fun C hC => ?_) D hD C hC e' he' e he (hi'.trans hi.symm)
        have := hy C hC
        simp only [White] at this
        split <;> rename_i hw <;> simp only [hw, if_true, if_false, Bool.false_eq_true] at this <;> simp [this]
      · exact ⟨0, fun C hC e he h => absurd ⟨C, hC, e, he, h⟩ hi⟩
    let Y : Nat → Int := fun i => ((pick i).choose : Int)
    have hY : ∀ C ∈ A, ∀ e ∈ [C.a, C.c], y e = rest p (Y (f e)) := fun C hC e he => by
      rw [← rest_val (y e), (pick (f e)).choose_spec C hC e he rfl]
    have e1 : pairing A (fun e => rest p (X (f e))) y = pairing A (fun e => rest p (X (f e))) fun e => rest p (Y (f e)) :=
      pairing_congr hY
    rw [e1, pairing_rest, rest_zero, zform_matrix hf]
    refine dvd_sumTo fun i hi => Int.dvd_mul_of_dvd_right ?_
    have := hk i hi
    simpa [X] using this
  obtain ⟨v, hv⟩ := killed_even h hA hc killed
  obtain ⟨C, hC, h0⟩ := hf.used 0 (by omega)
  obtain ⟨D, hD, h1⟩ := hf.used (j + 1) (by omega)
  have v0 : v = 0 := by
    have := hv C hC
    dsimp only at this
    rcases h0 with h0 | h0
    · rw [← this.1, h0]; exact (rest_zero 0).mpr (Int.dvd_zero _)
    · rw [← this.2.2.1, h0]; exact (rest_zero 0).mpr (Int.dvd_zero _)
  have := hv D hD
  dsimp only at this
  refine hz ((rest_zero (p := p) (z j)).mp ?_)
  rw [← v0]
  rcases h1 with h1 | h1
  · rw [← this.1, h1]
  · rw [← this.2.2.1, h1]

/-! ## The last change of a route -/

/-- Some row of size `m` in the spot of `A` makes a diagram of the unknot. The row may have any labels. -/
def Undone (A : List Coloured) (f : Nat → Nat) (n l h : Nat) (m : Int) : Prop :=
  ∃ (g : Nat → Nat) (u : Bool) (r t : Nat) (ls : List (Nat × Nat)) (bs : List (Bool × Bool × Bool)) (d : Diagram),
    rowSize u ls = m ∧ bs.length = ls.length + 1 ∧ (∀ x ∈ bs, x.1 = u) ∧ Along g l h r t ls ∧
    (∀ C ∈ A, g C.a = f C.a ∧ g C.c = f C.c) ∧ g l = f l ∧ g h = f h ∧
    Unknots d 0 ∧ Plain (A ++ paint (row u l h r t ls) bs) d ∧ Coherent (A ++ paint (row u l h r t ls) bs) ∧
    Regions (A ++ paint (row u l h r t ls) bs) g n

theorem Undone.det {A : List Coloured} {f : Nat → Nat} {n l h : Nat} {m a b : Int} (H : Undone A f n l h m)
    (hl : Line A f n l h a b) : a * m + b = 1 ∨ a * m + b = -1 := by
  obtain ⟨g, u, r, t, ls, bs, d, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := H
  rw [← hl g u r t ls bs h1 h2 h3 h4 h5 h6]
  exact unknot_det h7 h8 h9 h10

/-- The two numbers of a line are determined. -/
theorem Line.unique {A : List Coloured} {f : Nat → Nat} {n l h : Nat} {a b a' b' : Int} (H : Line A f n l h a b)
    (H' : Line A f n l h a' b') : a = a' ∧ b = b' := by
  have one := fun {a b} (H : Line A f n l h a b) => H f true l h [] [(true, true, true)] rfl (by simp) ⟨rfl, rfl, by simp⟩
    (fun _ _ => ⟨rfl, rfl⟩) rfl rfl
  have two := fun {a b} (H : Line A f n l h a b) => H f true l h [(l, h)] [(true, true, true), (true, true, true)] rfl (by simp)
    ⟨rfl, rfl, by simp⟩ (fun _ _ => ⟨rfl, rfl⟩) rfl rfl
  have h1 := (one H).symm.trans (one H')
  have h2 := (two H).symm.trans (two H')
  simp [rowSize] at h1 h2
  omega

/-- **The last change.** Let a diagram around a row have the determinant `a m + b`. If one crossing change outside the row gives the unknot
for three sizes `m`, `m + 1`, `m + 2` of the row, then `a` is twice a square, up to sign. -/
theorem last_change {X Y : List Coloured} {C : Coloured} {f : Nat → Nat} {n l h : Nat} {m a b : Int}
    (hl : Line (X ++ C :: Y) f n l h a b) (h0 : Undone (X ++ C.switch :: Y) f n l h m)
    (h1 : Undone (X ++ C.switch :: Y) f n l h (m + 1)) (h2 : Undone (X ++ C.switch :: Y) f n l h (m + 2)) :
    ∃ g : Int, a = 2 * (g * g) ∨ a = -2 * (g * g) := by
  obtain ⟨a₁, b₁, a', b', k1, k2, hs⟩ := spot_squared (X := X) (Y := Y) (C := C) (f := f) (n := n) (l := l) (h := h)
  rw [(hl.unique k1).1]
  exact hs.last (h0.det k2) (h1.det k2) (h2.det k2)

/-- No diagram whose determinants are `160 m + b` or `-160 m + b` can be undone by one change for three sizes in a row. -/
theorem not_160 {X Y : List Coloured} {C : Coloured} {f : Nat → Nat} {n l h : Nat} {m a b : Int} (ha : a = 160 ∨ a = -160)
    (hl : Line (X ++ C :: Y) f n l h a b) :
    ¬ (Undone (X ++ C.switch :: Y) f n l h m ∧ Undone (X ++ C.switch :: Y) f n l h (m + 1) ∧
      Undone (X ++ C.switch :: Y) f n l h (m + 2)) := fun ⟨h0, h1, h2⟩ => by
  obtain ⟨g, hg⟩ := last_change hl h0 h1 h2
  rcases ha with rfl | rfl <;> rcases hg with hg | hg
  · exact no_last_step 0 1 (.inl rfl) ⟨g, .inl (by omega)⟩
  · exact no_last_step 0 1 (.inl rfl) ⟨g, .inr (by omega)⟩
  · exact no_last_step 0 (-1) (.inr rfl) ⟨g, .inl (by omega)⟩
  · exact no_last_step 0 (-1) (.inr rfl) ⟨g, .inr (by omega)⟩

end KnotCert

#print axioms KnotCert.unknot_det
#print axioms KnotCert.last_change
#print axioms KnotCert.not_160
