import KnotCert.Tints

/-!
# From white regions to colourings

Let `x` give a number to each white region so that the Goeritz matrix kills it. `Fill` says that then there are numbers `B` for the black
regions with `x + B` the same on both sides of every crossing along the over strand. `x + B`, put on the edges, is Fox's colouring. In a
planar diagram this always works, since a sphere has no cycles that are not borders. Here it is proved by following the Reidemeister moves:
the round unknot has this property, and `fill_equivalent` says that every move keeps it.
-/

namespace KnotCert

variable {α : Type} [Lean.Grind.CommRing α]

/-- The edges beside a white corner have the same number. -/
def White (C : Coloured) (x : Nat → α) : Prop :=
  if C.white then x C.a = x C.b ∧ x C.c = x C.d else x C.b = x C.c ∧ x C.d = x C.a

def Black (C : Coloured) (x : Nat → α) : Prop :=
  if C.white then x C.b = x C.c ∧ x C.d = x C.a else x C.a = x C.b ∧ x C.c = x C.d

def Coloured.eps (α : Type) [Lean.Grind.CommRing α] (C : Coloured) : α := if C.white == C.under then 1 else -1

/-- The Goeritz form over any ring. -/
def pairing : List Coloured → (Nat → α) → (Nat → α) → α
  | [], _, _ => 0
  | C :: R, x, y => C.eps α * ((x C.a - x C.c) * (y C.a - y C.c)) + pairing R x y

def Flats (A : List Coloured) (x : Nat → α) : Prop := ∀ C ∈ A, White C x

/-- `x` is a function on the white regions that the Goeritz form kills. -/
def Killed (A : List Coloured) (x : Nat → α) : Prop := Flats A x ∧ ∀ y, Flats A y → pairing A x y = 0

def Meet (C : Coloured) (x B : Nat → α) : Prop :=
  Black C B ∧ if C.under then x C.b + B C.b = x C.d + B C.d else x C.a + B C.a = x C.c + B C.c

def Fill (α : Type) [Lean.Grind.CommRing α] (A : List Coloured) : Prop :=
  ∀ x : Nat → α, Killed A x → ∃ B : Nat → α, ∀ C ∈ A, Meet C x B

/-! ## Rereading, renaming -/

set_option linter.unusedSectionVars false

theorem flats_cons {C : Coloured} {R : List Coloured} {x : Nat → α} : Flats (C :: R) x ↔ White C x ∧ Flats R x := by simp [Flats]

theorem pairing_perm {A B : List Coloured} (h : A.Perm B) (x y : Nat → α) : pairing A x y = pairing B x y := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [pairing, ih]
  | swap => simp only [pairing]; grind
  | trans _ _ h1 h2 => exact h1.trans h2

theorem white_turn (C : Coloured) (x : Nat → α) : White C.turn x ↔ White C x := by
  rcases C with ⟨a, b, c, d, u, w, o, p⟩
  cases w <;> simp [White, Coloured.turn] <;> grind

theorem meet_turn (C : Coloured) (x B : Nat → α) : Meet C.turn x B ↔ Meet C x B := by
  rcases C with ⟨a, b, c, d, u, w, o, p⟩
  cases w <;> cases u <;> simp [Meet, Black, Coloured.turn] <;> grind

theorem pairing_turn {C : Coloured} {x y : Nat → α} (R : List Coloured) (hx : White C x) (hy : White C y) :
    pairing (C.turn :: R) x y = pairing (C :: R) x y := by
  rcases C with ⟨a, b, c, d, u, w, o, p⟩
  cases w <;> cases u <;> simp [White, pairing, Coloured.eps, Coloured.turn] at * <;> grind

theorem fill_congr {A B : List Coloured} (hf : ∀ x : Nat → α, Flats A x ↔ Flats B x)
    (hp : ∀ x y : Nat → α, Flats A x → Flats A y → pairing A x y = pairing B x y)
    (hm : ∀ x y : Nat → α, (∀ C ∈ A, Meet C x y) ↔ ∀ C ∈ B, Meet C x y) : Fill α A ↔ Fill α B := by
  have : ∀ x : Nat → α, Killed A x ↔ Killed B x := fun x => by
    constructor
    · exact fun ⟨h1, h2⟩ => ⟨(hf x).mp h1, fun y hy => by rw [← hp x y h1 ((hf y).mpr hy)]; exact h2 y ((hf y).mpr hy)⟩
    · exact fun ⟨h1, h2⟩ => ⟨(hf x).mpr h1, fun y hy => by rw [hp x y ((hf x).mpr h1) hy]; exact h2 y ((hf y).mp hy)⟩
  simp only [Fill, this, hm]

theorem Same.fill {A B} (h : Same A B) : Fill α A ↔ Fill α B := by
  induction h with
  | perm h =>
    exact fill_congr (fun x => ⟨fun H C hC => H C (h.mem_iff.mpr hC), fun H C hC => H C (h.mem_iff.mp hC)⟩)
      (fun x y _ _ => pairing_perm h x y)
      (fun x y => ⟨fun H C hC => H C (h.mem_iff.mpr hC), fun H C hC => H C (h.mem_iff.mp hC)⟩)
  | turn C R =>
    refine fill_congr (fun x => by rw [flats_cons, flats_cons, white_turn]) (fun x y hx hy => ?_) (fun x y => ?_)
    · exact (pairing_turn R (flats_cons.mp hx).1 (flats_cons.mp hy).1).symm
    · simp only [List.mem_cons, forall_eq_or_imp, meet_turn]
  | trans _ _ h1 h2 => exact h1.trans h2

theorem flats_map (f : Nat → Nat) (A : List Coloured) (x : Nat → α) :
    Flats (A.map (·.map f)) x ↔ Flats A fun n => x (f n) := by simp [Flats, White, Coloured.map]

theorem pairing_map (f : Nat → Nat) (A : List Coloured) (x y : Nat → α) :
    pairing (A.map (·.map f)) x y = pairing A (fun n => x (f n)) fun n => y (f n) := by
  induction A with
  | nil => rfl
  | cons C R ih => simp only [List.map_cons, pairing, ih]; rfl

theorem meet_map (f : Nat → Nat) (A : List Coloured) (x B : Nat → α) :
    (∀ C ∈ A.map (·.map f), Meet C x B) ↔ ∀ C ∈ A, Meet C (fun n => x (f n)) fun n => B (f n) := by
  simp [Meet, Black, Coloured.map]

/-- Equal on the edges of `R`. -/
def On (R : List Coloured) (x y : Nat → α) : Prop := ∀ C ∈ R, x C.a = y C.a ∧ x C.b = y C.b ∧ x C.c = y C.c ∧ x C.d = y C.d

theorem On.refl (R : List Coloured) (x : Nat → α) : On R x x := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem On.symm {R : List Coloured} {x y : Nat → α} (h : On R x y) : On R y x := fun C hC => by
  obtain ⟨h1, h2, h3, h4⟩ := h C hC; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩

theorem On.flats {R : List Coloured} {x y : Nat → α} (h : On R x y) (hx : Flats R x) : Flats R y := fun C hC => by
  obtain ⟨h1, h2, h3, h4⟩ := h C hC
  have := hx C hC; simpa only [White, h1, h2, h3, h4] using this

theorem On.pairing {R : List Coloured} {x x' y y' : Nat → α} (h : On R x x') (h' : On R y y') : pairing R x y = pairing R x' y' := by
  induction R with
  | nil => rfl
  | cons C R ih =>
    obtain ⟨h1, _, h3, _⟩ := h C (by simp); obtain ⟨k1, _, k3, _⟩ := h' C (by simp)
    simp only [KnotCert.pairing, h1, h3, k1, k3, ih (fun D hD => h D (by simp [hD])) fun D hD => h' D (by simp [hD])]

theorem On.meet {R : List Coloured} {x x' y y' : Nat → α} (h : On R x x') (h' : On R y y') (H : ∀ C ∈ R, Meet C x y) :
    ∀ C ∈ R, Meet C x' y' := fun C hC => by
  obtain ⟨h1, h2, h3, h4⟩ := h C hC; obtain ⟨k1, k2, k3, k4⟩ := h' C hC
  have := H C hC; simpa only [Meet, Black, h1, h2, h3, h4, k1, k2, k3, k4] using this

theorem pairing_sub (R : List Coloured) (x y z : Nat → α) (r : α) :
    pairing R x (fun n => y n - r * z n) = pairing R x y - r * pairing R x z := by
  induction R with
  | nil => simp only [pairing]; grind
  | cons C R ih => simp only [pairing, ih]; grind

theorem flats_sub {R : List Coloured} {y z : Nat → α} (r : α) (hy : Flats R y) (hz : Flats R z) :
    Flats R fun n => y n - r * z n := fun C hC => by
  have := hy C hC; have := hz C hC; simp only [White] at *; split <;> simp_all

/-! ## The kink -/

theorem fill_kink {C : Coloured} {R : List Coloured} {x p q : Nat} {f : Nat → Nat} (ha : C.a = x) (hb : C.b = x) (hc : C.c = p)
    (hd : C.d = q) (hx : Fresh R x) (hp : p ≠ x) (hq : q ≠ x) (hf : ∀ n, n ≠ q → f n = n) (hfq : f q = p) :
    Fill α (C :: R) ↔ Fill α (R.map (·.map f)) := by
  have hfp : f p = p := by
    by_cases e : p = q
    · rw [e, hfq, e]
    · exact hf p e
  let g : (Nat → α) → α → Nat → α := fun y s n => if n = x then s else y (f n)
  have gx : ∀ y s, g y s x = s := fun y s => by simp [g]
  have gp : ∀ y s, g y s p = y p := fun y s => by simp [g, hp, hfp]
  have gq : ∀ y s, g y s q = y p := fun y s => by simp [g, hq, hfq]
  have gR : ∀ y s, On R (g y s) fun n => y (f n) := fun y s D hD => by
    obtain ⟨h1, h2, h3, h4⟩ := hx D hD
    simp only [g, h1, h2, h3, h4, if_false, and_self]
  have back : ∀ y : Nat → α, y p = y q → (fun n => y (f n)) = y := fun y hy => by
    funext n
    by_cases e : n = q
    · subst e; simp [hfq, hy]
    · simp [hf n e]
  have up : ∀ y : Nat → α, Flats (R.map (·.map f)) y → Flats (C :: R) (g y (y p)) := fun y hy => by
    refine flats_cons.mpr ⟨?_, (gR y _).symm.flats ((flats_map f R y).mp hy)⟩
    simp [White, ha, hb, hc, hd, gx, gp, gq]
  have edge : ∀ y : Nat → α, Flats (C :: R) y → y p = y q ∧ (C.white = false → y x = y p) := fun y hy => by
    have := (flats_cons.mp hy).1
    simp only [White, ha, hb, hc, hd] at this
    split at this <;> simp_all
  constructor
  · intro H v ⟨hv, hv'⟩
    obtain ⟨B, hB⟩ := H (g v (v p)) ⟨up v hv, fun y hy => by
      have e := back y (edge y hy).1
      have := hv' y ((flats_map f R y).mpr (by rw [e]; exact (flats_cons.mp hy).2))
      rw [pairing_map, e] at this
      simp only [pairing, ha, hc, gx, gp]
      rw [(gR v _).pairing (On.refl R y), this]; grind⟩
    have h1 := hB C (by simp)
    have hpq : B p = B q := by
      simp only [Meet, Black, ha, hb, hc, hd, gx, gp, gq] at h1
      split at h1 <;> split at h1 <;> grind
    refine ⟨B, (meet_map f R v B).mpr ?_⟩
    rw [back B hpq]
    exact (gR v _).meet (On.refl R _) fun D hD => hB D (by simp [hD])
  · intro H v ⟨hv, hv'⟩
    obtain ⟨e1, e2⟩ := edge v hv
    have e3 : v x = v p := by
      cases hw : C.white with
      | false => exact e2 hw
      | true =>
        have hu : On R (fun n => if n = x then (1 : α) else 0) fun _ => 0 := fun D hD => by
          obtain ⟨h1, h2, h3, h4⟩ := hx D hD; simp [h1, h2, h3, h4]
        have h1 := hv' (fun n => if n = x then 1 else 0) (flats_cons.mpr
          ⟨by simp [White, ha, hb, hc, hd, hw, hp, hq], hu.symm.flats fun D _ => by simp [White]⟩)
        have h0 : pairing R v (fun _ => (0 : α)) = 0 := by
          clear H hv hv' hu h1 gR up edge hx
          induction R with
          | nil => rfl
          | cons D R ih => simp only [pairing, ih]; grind
        simp only [pairing, ha, hc, if_true, hp, if_false] at h1
        rw [(On.refl R v).pairing hu, h0] at h1
        simp only [Coloured.eps] at h1; split at h1 <;> grind
    have ev := back v e1
    obtain ⟨B, hB⟩ := H v ⟨(flats_map f R v).mpr (by rw [ev]; exact (flats_cons.mp hv).2), fun y hy => by
      have := hv' _ (up y hy)
      simp only [pairing, ha, hc, gx, gp] at this
      rw [(On.refl R v).pairing (gR y _)] at this
      rw [pairing_map, ev]; grind⟩
    rw [meet_map, ev] at hB
    refine ⟨g B (B p), fun D hD => ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD
    · simp only [Meet, Black, ha, hb, hc, hd, gx, gp, gq]
      split <;> split <;> grind
    · exact (On.refl R v).meet (gR B _).symm hB D hD

/-! ## The triangle -/

theorem fill_triangle_white {R : List Coloured} {x y z a a' b b' c c' : Nat} {u₁ u₂ u₃ o p r : Bool}
    (hx : Fresh R x) (hy : Fresh R y) (hz : Fresh R z) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hout : ∀ n ∈ [a, a', b, b', c, c'], n ≠ x ∧ n ≠ y ∧ n ≠ z) (hu : Mixed u₁ u₂ u₃) :
    Fill α (star x y z a a' b b' c c' u₁ u₂ u₃ true o p r R) ↔ Fill α (delta x y z a a' b b' c c' u₁ u₂ u₃ true o p r R) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout
  obtain ⟨ha, ha', hb, hb', hc, hc'⟩ := hout
  let P : (Nat → α) → α → α → α → Nat → α := fun v i j k n => if n = x then i else if n = y then j else if n = z then k else v n
  have Px : ∀ v i j k, P v i j k x = i := fun v i j k => by simp [P]
  have Py : ∀ v i j k, P v i j k y = j := fun v i j k => by simp [P, hxy.symm]
  have Pz : ∀ v i j k, P v i j k z = k := fun v i j k => by simp [P, hyz.symm, hxz.symm]
  have Pn : ∀ n, n ≠ x ∧ n ≠ y ∧ n ≠ z → ∀ v i j k, P v i j k n = v n := fun n hn v i j k => by simp [P, hn]
  have PR : ∀ v i j k, On R (P v i j k) v := fun v i j k => by
    intro D hD
    obtain ⟨h1, h2, h3, h4⟩ := hx D hD; obtain ⟨k1, k2, k3, k4⟩ := hy D hD; obtain ⟨l1, l2, l3, l4⟩ := hz D hD
    simp only [P, h1, h2, h3, h4, k1, k2, k3, k4, l1, l2, l3, l4, if_false, and_self]
  have rf : ∀ v : Nat → α, On R v v := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  let sn : Bool → α := fun u => if u then 1 else -1
  let S := star x y z a a' b b' c c' u₁ u₂ u₃ true o p r R
  let D := delta x y z a a' b b' c c' u₁ u₂ u₃ true o p r R
  have fS : ∀ v : Nat → α, Flats S v ↔ (v x = v y ∧ v a = v a') ∧ (v y = v z ∧ v b = v b') ∧ (v z = v x ∧ v c = v c') ∧ Flats R v := by
    intro v; simp only [S, star, flats_cons, White, if_true]
  have fD : ∀ v : Nat → α, Flats D v ↔ (v b = v x ∧ v y = v c') ∧ (v c = v y ∧ v z = v a') ∧ (v a = v z ∧ v x = v b') ∧ Flats R v := by
    intro v; simp [D, delta, flats_cons, White]
  have qS : ∀ v v' : Nat → α, pairing S v v' = sn u₁ * ((v x - v a) * (v' x - v' a)) + (sn u₂ * ((v y - v b) * (v' y - v' b)) +
      (sn u₃ * ((v z - v c) * (v' z - v' c)) + pairing R v v')) := by
    intro v v'; simp only [S, star, pairing, Coloured.eps, sn]; cases u₁ <;> cases u₂ <;> cases u₃ <;> rfl
  have qD : ∀ v v' : Nat → α, pairing D v v' = -sn u₁ * ((v c' - v x) * (v' c' - v' x)) + (-sn u₂ * ((v a' - v y) * (v' a' - v' y)) +
      (-sn u₃ * ((v b' - v z) * (v' b' - v' z)) + pairing R v v')) := by
    intro v v'; simp only [D, delta, pairing, Coloured.eps, sn]; cases u₁ <;> cases u₂ <;> cases u₃ <;> simp <;> grind
  have mS : ∀ v B : Nat → α, (∀ C ∈ S, Meet C v B) ↔ Meet ⟨x, y, a, a', u₁, true, o, p⟩ v B ∧ Meet ⟨y, z, b, b', u₂, true, !p, r⟩ v B ∧
      Meet ⟨z, x, c, c', u₃, true, !r, !o⟩ v B ∧ ∀ C ∈ R, Meet C v B := by
    intro v B; simp only [S, star, List.mem_cons, forall_eq_or_imp]
  have mD : ∀ v B : Nat → α, (∀ C ∈ D, Meet C v B) ↔ Meet ⟨c', b, x, y, u₁, false, o, p⟩ v B ∧ Meet ⟨a', c, y, z, u₂, false, !p, r⟩ v B ∧
      Meet ⟨b', a, z, x, u₃, false, !r, !o⟩ v B ∧ ∀ C ∈ R, Meet C v B := by
    intro v B; simp only [D, delta, List.mem_cons, forall_eq_or_imp, Bool.not_true]
  -- the value in the middle of the star, and the black one in the middle of the triangle
  let m : (Nat → α) → α := fun v => (sn u₁ + sn u₂ + sn u₃) * (sn u₁ * v a + sn u₂ * v b + sn u₃ * v c)
  show Fill α S ↔ Fill α D
  constructor
  · intro H v ⟨hv, hv'⟩
    rw [fD] at hv
    have hs : ∀ s, Flats S (P v s s s) := fun s => by
      rw [fS]; simp only [Px, Py, Pz, Pn _ ha, Pn _ ha', Pn _ hb, Pn _ hb', Pn _ hc, Pn _ hc']
      exact ⟨⟨trivial, by grind⟩, ⟨trivial, by grind⟩, ⟨trivial, by grind⟩, (PR _ _ _ _).symm.flats hv.2.2.2⟩
    obtain ⟨B, hB⟩ := H (P v (m v) (m v) (m v)) ⟨hs _, fun w hw => by
      rw [fS] at hw
      have := hv' (P w (w b) (w c) (w a)) (by
        rw [fD]; simp only [Px, Py, Pz, Pn _ ha, Pn _ ha', Pn _ hb, Pn _ hb', Pn _ hc, Pn _ hc']
        exact ⟨⟨trivial, by grind⟩, ⟨trivial, by grind⟩, ⟨trivial, by grind⟩, (PR _ _ _ _).symm.flats hw.2.2.2⟩)
      rw [qD, (rf v).pairing (PR _ _ _ _)] at this
      rw [qS, (PR _ _ _ _).pairing (rf w)]
      simp only [Px, Py, Pz, Pn _ ha, Pn _ ha', Pn _ hb, Pn _ hb', Pn _ hc, Pn _ hc'] at this ⊢
      revert hu this; simp only [m, sn, Mixed]
      cases u₁ <;> cases u₂ <;> cases u₃ <;> simp <;> grind⟩
    rw [mS] at hB
    simp only [Meet, Black, Px, Py, Pz, Pn _ ha, Pn _ ha', Pn _ hb, Pn _ hb', Pn _ hc, Pn _ hc'] at hB
    have hR := (PR v _ _ _).meet (rf B) hB.2.2.2
    let T : α → Nat → α := fun t => P B t t t
    have goal : ∃ t, ∀ C ∈ D, Meet C v (T t) := by
      refine ⟨if u₁ then v b + B b - v c else v c + B b - v b, ?_⟩
      rw [mD]
      refine ⟨?_, ?_, ?_, (rf v).meet (PR _ _ _ _).symm hR⟩ <;>
        simp only [T, Meet, Black, Px, Py, Pz, Pn _ ha, Pn _ ha', Pn _ hb, Pn _ hb', Pn _ hc, Pn _ hc'] <;>
        revert hu hB <;> simp only [m, sn, Mixed] <;>
        cases u₁ <;> cases u₂ <;> cases u₃ <;> simp <;> grind
    obtain ⟨t, ht⟩ := goal
    exact ⟨_, ht⟩
  · intro H v ⟨hv, hv'⟩
    rw [fS] at hv
    have hm : v x = m v := by
      have := hv' (P (fun _ => 0) 1 1 1) (by
        rw [fS]; simp only [Px, Py, Pz, Pn _ ha, Pn _ ha', Pn _ hb, Pn _ hb', Pn _ hc, Pn _ hc']
        exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, (PR _ _ _ _).symm.flats fun D _ => by simp [White]⟩)
      have h0 : ∀ R : List Coloured, pairing R v (fun _ => (0 : α)) = 0 := fun R => by
        induction R with
        | nil => rfl
        | cons D R ih => simp only [pairing, ih]; grind
      rw [qS, (rf v).pairing (PR _ _ _ _), h0] at this
      simp only [Px, Py, Pz, Pn _ ha, Pn _ hb, Pn _ hc] at this
      revert hu this; simp only [m, sn, Mixed]
      cases u₁ <;> cases u₂ <;> cases u₃ <;> simp <;> grind
    obtain ⟨B, hB⟩ := H (P v (v b) (v c) (v a)) ⟨by
      rw [fD]; simp only [Px, Py, Pz, Pn _ ha, Pn _ ha', Pn _ hb, Pn _ hb', Pn _ hc, Pn _ hc']
      exact ⟨⟨trivial, by grind⟩, ⟨trivial, by grind⟩, ⟨trivial, by grind⟩, (PR _ _ _ _).symm.flats hv.2.2.2⟩, fun w hw => by
      rw [fD] at hw
      have := hv' (P w (w a) (w a) (w a)) (by
        rw [fS]; simp only [Px, Py, Pz, Pn _ ha, Pn _ ha', Pn _ hb, Pn _ hb', Pn _ hc, Pn _ hc']
        exact ⟨⟨trivial, by grind⟩, ⟨trivial, by grind⟩, ⟨trivial, by grind⟩, (PR _ _ _ _).symm.flats hw.2.2.2⟩)
      rw [qS, (rf v).pairing (PR _ _ _ _)] at this
      rw [qD, (PR _ _ _ _).pairing (rf w)]
      simp only [Px, Py, Pz, Pn _ ha, Pn _ ha', Pn _ hb, Pn _ hb', Pn _ hc, Pn _ hc'] at this ⊢
      revert hu this hm; simp only [m, sn, Mixed]
      cases u₁ <;> cases u₂ <;> cases u₃ <;> simp <;> grind⟩
    rw [mD] at hB
    simp only [Meet, Black, Px, Py, Pz, Pn _ ha, Pn _ ha', Pn _ hb, Pn _ hb', Pn _ hc, Pn _ hc'] at hB
    have hR := (PR v _ _ _).meet (rf B) hB.2.2.2
    refine ⟨P B (B a') (B a) (B b), ?_⟩
    rw [mS]
    refine ⟨?_, ?_, ?_, (rf v).meet (PR _ _ _ _).symm hR⟩ <;>
      simp only [Meet, Black, Px, Py, Pz, Pn _ ha, Pn _ ha', Pn _ hb, Pn _ hb', Pn _ hc, Pn _ hc'] <;>
      revert hu hB hm <;> simp only [m, sn, Mixed] <;>
      cases u₁ <;> cases u₂ <;> cases u₃ <;> simp <;> grind

theorem fill_triangle {R : List Coloured} {A B C : Coloured} {x y z a a' b b' c c' : Nat}
    (hA : A.lab = (x, y, a, a')) (hB : B.lab = (y, z, b, b')) (hC : C.lab = (z, x, c, c'))
    (hocc : ∀ n, occ n (A :: B :: C :: R) ≤ 2) (hu : Mixed A.under B.under C.under) (h : Coherent (A :: B :: C :: R)) :
    Fill α (A :: B :: C :: R) ↔ Fill α (A.passed c' b :: B.passed a' c :: C.passed b' a :: R) := by
  rcases A with ⟨a1, a2, a3, a4, u₁, w, o, p⟩
  rcases B with ⟨b1, b2, b3, b4, u₂, w₂, p₂, r⟩
  rcases C with ⟨c1, c2, c3, c4, u₃, w₃, r₃, o₃⟩
  simp only [Coloured.lab, Prod.mk.injEq] at hA hB hC
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hA
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hB
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hC
  simp only [occ_cons] at hocc
  obtain ⟨key, n12, n23, n13⟩ := triangle_fresh hocc
  have hx := key c2 (by simp); have hy := key b1 (by simp); have hz := key c1 (by simp)
  have fx := fresh_of_occ hx.1; have fy := fresh_of_occ hy.1; have fz := fresh_of_occ hz.1
  have sums : ∀ g : Nat → Int,
      sg w * (g c2 - g b1 + g a3 - g a4) + (sg w₂ * (g b1 - g c1 + g b3 - g b4) +
        (sg w₃ * (g c1 - g c2 + g c3 - g c4) + sidesOf R g)) = 0 ∧
      sg o * (g c2 - g a3) + sg p * (g b1 - g a4) + (sg p₂ * (g b1 - g b3) +
        sg r * (g c1 - g b4) + (sg r₃ * (g c1 - g c3) + sg o₃ * (g c2 - g c4) + flowOf R g)) = 0 := fun g => h g
  have vx : at_ c2 c2 = 1 ∧ at_ c2 b1 = 0 ∧ at_ c2 c1 = 0 := by simp [at_, n12.symm, n13.symm]
  have vy : at_ b1 c2 = 0 ∧ at_ b1 b1 = 1 ∧ at_ b1 c1 = 0 := by simp [at_, n12, n23.symm]
  have vz : at_ c1 c2 = 0 ∧ at_ c1 b1 = 0 ∧ at_ c1 c1 = 1 := by simp [at_, n13, n23]
  have out : ∀ n, (∀ m ∈ [a3, a4, b3, b4, c3, c4], m ≠ n) → at_ n a3 = 0 ∧ at_ n a4 = 0 ∧
      at_ n b3 = 0 ∧ at_ n b4 = 0 ∧ at_ n c3 = 0 ∧ at_ n c4 = 0 := by
    intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn; simp [at_, hn]
  have sx := sums (at_ c2); have sy := sums (at_ b1); have sz := sums (at_ c1)
  simp only [vx, out c2 hx.2, sides_at fx, flow_at fx] at sx
  simp only [vy, out b1 hy.2, sides_at fy, flow_at fy] at sy
  simp only [vz, out c1 hz.2, sides_at fz, flow_at fz] at sz
  have e1 : w₃ = w := sg_inj (by omega)
  have e2 : w₂ = w := sg_inj (by omega)
  have e3 : o₃ = !o := sg_neg (by omega)
  have e4 : p₂ = !p := sg_neg (by omega)
  have e5 : r₃ = !r := sg_neg (by omega)
  subst e1 e2 e3 e4 e5
  have hout : ∀ n ∈ [a3, a4, b3, b4, c3, c4], n ≠ c2 ∧ n ≠ b1 ∧ n ≠ c1 := fun n hn => ⟨hx.2 n hn, hy.2 n hn, hz.2 n hn⟩
  cases w₂ with
  | true => exact fill_triangle_white fx fy fz n12 n23 n13 hout hu
  | false =>
    -- after a half turn, the move from the black face is the move back to a white one
    have h1 := (half_turns ⟨c2, b1, a3, a4, u₁, false, o, p⟩ ⟨b1, c1, b3, b4, u₂, false, !p, r⟩
      ⟨c1, c2, c3, c4, u₃, false, !r, !o⟩ R).fill (α := α)
    have h2 := (half_turns ⟨c4, b3, c2, b1, u₁, true, o, p⟩ ⟨a4, c3, b1, c1, u₂, true, !p, r⟩
      ⟨b4, a3, c1, c2, u₃, true, !r, !o⟩ R).fill (α := α)
    have h3 := fill_triangle_white (α := α) (a := c4) (a' := b3) (b := a4) (b' := c3) (c := b4) (c' := a3)
      (o := !o) (p := !p) (r := !r) fx fy fz n12 n23 n13
      (fun n hn => hout n (by simp only [List.mem_cons, List.not_mem_nil, or_false] at *; omega)) hu
    simp only [star, delta, Coloured.passed, Coloured.turn, Bool.not_not, Bool.not_true, Bool.not_false] at *
    rw [h1, h2, h3]

/-! ## The two-sided face -/

attribute [local instance] Lean.Grind.Ring.intCast

/-- The sum of `Coloured.sides`, over any ring. -/
def sideSum : List Coloured → (Nat → α) → α
  | [], _ => 0
  | C :: R, g => (if C.white then 1 else -1) * (g C.a - g C.b + g C.c - g C.d) + sideSum R g

theorem sideSum_add (R : List Coloured) (g h : Nat → α) (r : α) :
    sideSum R (fun n => g n + r * h n) = sideSum R g + r * sideSum R h := by
  induction R with
  | nil => simp only [sideSum]; grind
  | cons C R ih => simp only [sideSum, ih]; grind

theorem sideSum_cast (R : List Coloured) (g : Nat → Int) :
    sideSum R (fun n => ((g n : Int) : α)) = ((total (·.sides g) R : Int) : α) := by
  induction R with
  | nil => simp only [sideSum, total]; grind
  | cons C R ih =>
    simp only [sideSum, total, ih, Coloured.sides, sg]
    cases C.white <;> simp only [if_true, if_false, Bool.false_eq_true] <;> grind

theorem sideSum_on {R : List Coloured} {g h : Nat → α} (H : On R g h) : sideSum R g = sideSum R h := by
  induction R with
  | nil => rfl
  | cons C R ih =>
    obtain ⟨h1, h2, h3, h4⟩ := H C (by simp)
    simp only [sideSum, h1, h2, h3, h4, ih fun D hD => H D (by simp [hD])]

theorem labels_below (R : List Coloured) : ∃ N, ∀ C ∈ R, C.a < N ∧ C.b < N ∧ C.c < N ∧ C.d < N := by
  induction R with
  | nil => exact ⟨0, by simp⟩
  | cons C R ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + C.a + C.b + C.c + C.d + 1, fun D hD => ?_⟩
    rcases List.mem_cons.mp hD with rfl | hD
    · omega
    · have := hN D hD; omega

theorem sideSum_zero {A : List Coloured} (h : Coherent A) (g : Nat → α) : sideSum A g = 0 := by
  have key : ∀ N, sideSum A (fun e => if e < N then g e else 0) = 0 := by
    intro N
    induction N with
    | zero =>
      have := sideSum_cast (α := α) A fun _ => 0
      rw [(h _).1] at this
      simp only [Nat.not_lt_zero, if_false]
      rw [show (fun _ => (0 : α)) = fun _ => ((0 : Int) : α) by funext; grind, this]; grind
    | succ N ih =>
      have e : (fun e => if e < N + 1 then g e else 0) =
          fun e => (if e < N then g e else 0) + g N * ((at_ N e : Int) : α) := by
        funext e; simp only [at_]
        by_cases h1 : e = N
        · subst h1; simp only [Nat.lt_succ_self, Nat.lt_irrefl, if_true, if_false]; grind
        · by_cases h2 : e < N
          · rw [if_pos (by omega), if_pos h2, if_neg h1]; grind
          · rw [if_neg (by omega), if_neg h2, if_neg h1]; grind
      rw [e, sideSum_add, ih, sideSum_cast, (h _).1]; grind
  obtain ⟨N, hN⟩ := labels_below A
  rw [← key N]
  refine sideSum_on fun C hC => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hN C hC
  simp only [h1, h2, h3, h4, if_true, and_self]

/-- Summing by parts. -/
theorem pairing_sides {R : List Coloured} {v B y : Nat → α} (hv : Flats R v) (hy : Flats R y) (hB : ∀ C ∈ R, Meet C v B) :
    pairing R v y = sideSum R fun n => B n * y n := by
  induction R with
  | nil => rfl
  | cons C R ih =>
    rw [flats_cons] at hv hy
    have h := hB C (by simp)
    simp only [pairing, sideSum, ih hv.2 hy.2 fun D hD => hB D (by simp [hD])]
    have h1 := hv.1; have h2 := hy.1
    rcases C with ⟨a, b, c, d, u, w, o, p⟩
    cases w <;> cases u <;> simp [White, Meet, Black, Coloured.eps] at h h1 h2 ⊢ <;> grind

theorem sideSum_flat {R : List Coloured} {y : Nat → α} (hy : Flats R y) : sideSum R y = 0 := by
  induction R with
  | nil => rfl
  | cons C R ih =>
    rw [flats_cons] at hy
    have h2 := hy.1
    simp only [sideSum, ih hy.2]
    rcases C with ⟨a, b, c, d, u, w, o, p⟩
    cases w <;> simp [White] at h2 ⊢ <;> grind

/-- Going round a white region with it on one side: from `e` the border goes on to `e'`. -/
def Coloured.next (C : Coloured) (e e' : Nat) : Prop :=
  if C.white then (e = C.a ∧ e' = C.b) ∨ (e = C.c ∧ e' = C.d) else (e = C.b ∧ e' = C.c) ∨ (e = C.d ∧ e' = C.a)

/-- How often the border arrives at `n`. -/
def arrivals (R : List Coloured) (n : Nat) : Int :=
  total (fun C => if C.white then ind C.b n + ind C.d n else ind C.c n + ind C.a n) R

theorem arrivals_occ (R : List Coloured) (n : Nat) : total (·.sides (at_ n)) R + 2 * arrivals R n = occ n R := by
  induction R with
  | nil => rfl
  | cons C R ih =>
    rw [occ_cons, ← ih]
    have e2 : ∀ m, at_ n m = ind m n := fun m => rfl
    simp only [arrivals, total, Coloured.sides, e2, sg]
    cases C.white <;> simp <;> omega

theorem arrivals_nonneg (R : List Coloured) (n : Nat) : 0 ≤ arrivals R n := by
  induction R with
  | nil => exact Int.le_refl _
  | cons C R ih =>
    simp only [arrivals, total] at *
    have := ind_nonneg C.a n; have := ind_nonneg C.b n; have := ind_nonneg C.c n; have := ind_nonneg C.d n
    split <;> omega

theorem arrives {R : List Coloured} {C : Coloured} {e n : Nat} (hC : C ∈ R) (h : C.next e n) : 1 ≤ arrivals R n := by
  induction R with
  | nil => simp at hC
  | cons D R ih =>
    have h0 := arrivals_nonneg R n
    have := ind_nonneg D.a n; have := ind_nonneg D.b n; have := ind_nonneg D.c n; have := ind_nonneg D.d n
    rcases List.mem_cons.mp hC with rfl | hC
    · simp only [Coloured.next] at h
      simp only [arrivals, total] at *
      split at h <;> rename_i hw <;> simp only [hw, if_true, if_false, Bool.false_eq_true] <;>
        rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> have := ind_eq h.symm <;> omega
    · have := ih hC; simp only [arrivals, total] at *; split <;> omega

theorem next_unique {R : List Coloured} {C D : Coloured} {e e' n : Nat} (hn : arrivals R n ≤ 1) (hC : C ∈ R) (hD : D ∈ R)
    (h : C.next e n) (h' : D.next e' n) : e = e' := by
  induction R with
  | nil => simp at hC
  | cons E R ih =>
    have h0 := arrivals_nonneg R n
    have i1 := ind_nonneg E.a n; have i2 := ind_nonneg E.b n; have i3 := ind_nonneg E.c n; have i4 := ind_nonneg E.d n
    have one : ∀ {e}, E.next e n → arrivals R n ≤ 0 := fun {e} h => by
      simp only [Coloured.next] at h
      simp only [arrivals, total] at *
      split at h <;> rename_i hw <;> simp only [hw, if_true, if_false, Bool.false_eq_true] at hn <;>
        rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> have := ind_eq h.symm <;> omega
    rcases List.mem_cons.mp hC with rfl | hC' <;> rcases List.mem_cons.mp hD with rfl | hD'
    · simp only [Coloured.next] at h h'
      have hn' : (if D.white then ind D.b n + ind D.d n else ind D.c n + ind D.a n) + arrivals R n ≤ 1 := hn
      split at h <;> rename_i hw <;> simp only [hw, if_true, if_false, Bool.false_eq_true] at hn' h' <;>
        rcases h with ⟨h1, h⟩ | ⟨h1, h⟩ <;> rcases h' with ⟨h2, h'⟩ | ⟨h2, h'⟩ <;>
        first
          | exact h1.trans h2.symm
          | (have := ind_eq h.symm; have := ind_eq h'.symm; omega)
    · have h1 := one h
      have h2 := arrives hD' h'
      omega
    · have h1 : arrivals R n ≤ 0 := one h'
      have h2 : 1 ≤ arrivals R n := arrives hC' h
      omega
    · refine ih ?_ hC' hD'
      have hn' : (if E.white then ind E.b n + ind E.d n else ind E.c n + ind E.a n) + arrivals R n ≤ 1 := hn
      split at hn' <;> omega

/-- The border of a white region from `s` on. -/
inductive Along' (R : List Coloured) (s : Nat) : Nat → Prop
  | start : Along' R s s
  | next {C e e'} : C ∈ R → C.next e e' → Along' R s e → Along' R s e'

open Classical in
/-- If the border does not come back to `s`, the edges after `s` are those of whole regions. -/
theorem flats_along {R : List Coloured} {s : Nat} (hs : arrivals R s ≤ 0) (h : ∀ n, arrivals R n ≤ 1) :
    ∃ z : Nat → α, Flats R z ∧ (∀ e, Along' R s e → z e = 1) ∧ ∀ e, ¬Along' R s e → z e = 0 := by
  refine ⟨fun e => if Along' R s e then 1 else 0, ?_, fun e he => if_pos he, fun e he => if_neg he⟩
  have key : ∀ C ∈ R, ∀ e e', C.next e e' → (Along' R s e ↔ Along' R s e') := fun C hC e e' hn => by
    refine ⟨.next hC hn, fun h' => ?_⟩
    cases h' with
    | start => have := arrives hC hn; omega
    | next hD hm h'' => rwa [next_unique (h e') hC hD hn hm]
  intro C hC
  have k := key C hC
  simp only [Coloured.next] at k
  simp only [White]
  split <;> rename_i hw <;> simp only [hw, if_true, if_false, Bool.false_eq_true] at k
  · exact ⟨by simp only [k C.a C.b (.inl ⟨rfl, rfl⟩)], by simp only [k C.c C.d (.inr ⟨rfl, rfl⟩)]⟩
  · exact ⟨by simp only [k C.b C.c (.inl ⟨rfl, rfl⟩)], by simp only [k C.d C.a (.inr ⟨rfl, rfl⟩)]⟩

/-- `hwhite` and `hblack` say that `p` and `q` still border a common region once the two crossings are gone. -/
theorem fill_bigon {R : List Coloured} {x y p q p' q' : Nat} {u w o r w' o' r' : Bool} {f : Nat → Nat}
    (hx : Fresh R x) (hy : Fresh R y) (hxy : x ≠ y)
    (hpx : p ≠ x ∧ p ≠ y) (hqx : q ≠ x ∧ q ≠ y) (hpx' : p' ≠ x ∧ p' ≠ y) (hqx' : q' ≠ x ∧ q' ≠ y)
    (hfp : f p' = f p) (hfq : f q' = f q)
    (hback : ∀ (v : Nat → α), v p = v p' → v q = v q' → ∀ n, v (f n) = v n)
    (hwhite : w = true → ∀ v : Nat → α, Flats R v → v p = v q)
    (hblack : w = false → ∀ v : Nat → α, (∀ C ∈ R, Black C v) → v p = v q)
    (hocc : ∀ n, occ n (⟨x, y, p, q, u, w, o, r⟩ :: ⟨y, x, q', p', !u, w', o', r'⟩ :: R) ≤ 2)
    (h : Coherent (⟨x, y, p, q, u, w, o, r⟩ :: ⟨y, x, q', p', !u, w', o', r'⟩ :: R)) :
    Fill α (⟨x, y, p, q, u, w, o, r⟩ :: ⟨y, x, q', p', !u, w', o', r'⟩ :: R) ↔ Fill α (R.map (·.map f)) := by
  have hyx := hxy.symm
  have hw : w' = w := by
    have : sg w * (at_ x x - at_ x y + at_ x p - at_ x q) + (sg w' * (at_ x y - at_ x x + at_ x q' - at_ x p') + sidesOf R (at_ x)) = 0 := (h (at_ x)).1
    simp only [sides_at hx, at_, hpx, hqx, hpx', hqx', hyx] at this
    apply sg_inj; simp at this; omega
  subst hw
  let A : List Coloured := ⟨x, y, p, q, u, w', o, r⟩ :: ⟨y, x, q', p', !u, w', o', r'⟩ :: R
  let g : (Nat → α) → α → α → Nat → α := fun v s t n => if n = x then s else if n = y then t else v (f n)
  have gx : ∀ v s t, g v s t x = s := fun v s t => by simp [g]
  have gy : ∀ v s t, g v s t y = t := fun v s t => by simp [g, hyx]
  have gp : ∀ v s t, g v s t p = v (f p) := fun v s t => by simp [g, hpx]
  have gq : ∀ v s t, g v s t q = v (f q) := fun v s t => by simp [g, hqx]
  have gp' : ∀ v s t, g v s t p' = v (f p) := fun v s t => by simp [g, hpx', hfp]
  have gq' : ∀ v s t, g v s t q' = v (f q) := fun v s t => by simp [g, hqx', hfq]
  have gR : ∀ v s t, On R (g v s t) fun n => v (f n) := fun v s t => by
    intro D hD
    obtain ⟨h1, h2, h3, h4⟩ := hx D hD; obtain ⟨k1, k2, k3, k4⟩ := hy D hD
    simp only [g, h1, h2, h3, h4, k1, k2, k3, k4, if_false, and_self]
  have back : ∀ v : Nat → α, v p = v p' → v q = v q' → (fun n => v (f n)) = v := fun v h1 h2 => funext (hback v h1 h2)
  have rf := On.refl (α := α) R
  let e : α := if w' == u then 1 else -1
  have qA : ∀ v v' : Nat → α, pairing A v v' = e * ((v x - v p) * (v' x - v' p)) + (-e * ((v y - v q') * (v' y - v' q')) + pairing R v v') := by
    intro v v'; simp only [A, pairing, Coloured.eps, e]; cases u <;> cases w' <;> simp <;> grind
  have mA : ∀ v B : Nat → α, (∀ C ∈ A, Meet C v B) ↔ Meet ⟨x, y, p, q, u, w', o, r⟩ v B ∧ Meet ⟨y, x, q', p', !u, w', o', r'⟩ v B ∧
      ∀ C ∈ R, Meet C v B := by intro v B; simp only [A, List.mem_cons, forall_eq_or_imp]
  show Fill α A ↔ _
  cases w' with
  | false =>
    have fA : ∀ v : Nat → α, Flats A v ↔ (v y = v p ∧ v q = v x) ∧ (v x = v q' ∧ v p' = v y) ∧ Flats R v := by
      intro v; simp [A, flats_cons, White]
    have up : ∀ v : Nat → α, Flats (R.map (·.map f)) v → Flats A (g v (v (f q)) (v (f p))) := fun v hv => by
      rw [fA]; simp only [gx, gy, gp, gq, gp', gq']
      exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, (gR _ _ _).symm.flats ((flats_map f R v).mp hv)⟩
    constructor
    · intro H v ⟨hv, hv'⟩
      obtain ⟨B, hB⟩ := H _ ⟨up v hv, fun z hz => by
        rw [fA] at hz
        have ez := back z (by grind) (by grind)
        have := hv' z ((flats_map f R z).mpr (by rw [ez]; exact hz.2.2))
        rw [pairing_map, ez] at this
        rw [qA, (gR _ _ _).pairing (rf z), this]; simp only [gx, gy, gp, gq']; grind⟩
      rw [mA] at hB
      obtain ⟨h1, h2, h3⟩ := hB
      have eB : (fun n => B (f n)) = B := back B
        (by simp only [Meet, Black, gx, gy, gp, gq, gp', gq'] at h1 h2; cases u <;> simp at h1 h2 <;> grind)
        (by simp only [Meet, Black, gx, gy, gp, gq, gp', gq'] at h1 h2; cases u <;> simp at h1 h2 <;> grind)
      refine ⟨B, (meet_map f R v B).mpr ?_⟩
      rw [eB]; exact (gR _ _ _).meet (rf B) h3
    · intro H v ⟨hv, hv'⟩
      have hvf := (fA v).mp hv
      have ev := back v (by grind) (by grind)
      obtain ⟨B, hB⟩ := H v ⟨(flats_map f R v).mpr (by rw [ev]; exact hvf.2.2), fun z hz => by
        have := hv' _ (up z hz)
        rw [qA, (rf v).pairing (gR _ _ _)] at this
        simp only [gx, gy, gp, gq'] at this
        rw [pairing_map, ev]; grind⟩
      rw [meet_map, ev] at hB
      have hpq := hblack rfl (fun n => B (f n)) fun C hC => (hB C hC).1
      let s := if u then v q + B (f q) - v p else v p + B (f p) - v q
      refine ⟨g B s s, (mA _ _).mpr ⟨?_, ?_, (rf v).meet (gR _ _ _).symm hB⟩⟩ <;>
        simp only [Meet, Black, gx, gy, gp, gq, gp', gq', s] <;> cases u <;> simp <;> grind
  | true =>
    have fA : ∀ v : Nat → α, Flats A v ↔ (v x = v y ∧ v p = v q) ∧ (v y = v x ∧ v q' = v p') ∧ Flats R v := by
      intro v; simp [A, flats_cons, White]
    have sum : ∀ z : Nat → α, sideSum R z = z q - z p + z p' - z q' := fun z => by
      have := sideSum_zero h z
      simp only [sideSum, if_true] at this; grind
    obtain ⟨w₀, w1, w2, w3, w4, w5⟩ : ∃ w₀ : Nat → α, Flats R w₀ ∧ w₀ p = 0 ∧ w₀ q = 0 ∧ w₀ p' = 1 ∧ w₀ q' = 1 := by
      have one : ∀ n, arrivals A n ≤ 1 := fun n => by
        have h1 := arrivals_occ A n; have h2 := hocc n; have h3 : total (·.sides (at_ n)) A = 0 := (h (at_ n)).1
        have h4 : occ n A ≤ 2 := h2
        omega
      have split' : ∀ n, arrivals A n = ind y n + ind q n + (ind x n + ind p' n + arrivals R n) := fun n => rfl
      have low : arrivals R p' ≤ 0 ∧ q ≠ p' := by
        have h1 := one p'; rw [split', ind_self] at h1
        have := ind_nonneg y p'; have := ind_nonneg q p'; have := ind_nonneg x p'; have := arrivals_nonneg R p'
        exact ⟨by omega, fun h => by have := ind_eq h; omega⟩
      have lowq : arrivals R q ≤ 0 := by
        have h1 := one q; rw [split', ind_self] at h1
        have := ind_nonneg y q; have := ind_nonneg p' q; have := ind_nonneg x q; omega
      obtain ⟨z, flat, z1, z0⟩ := flats_along (α := α) low.1 fun n => by
        have h1 := one n; rw [split'] at h1
        have := ind_nonneg y n; have := ind_nonneg p' n; have := ind_nonneg x n; have := ind_nonneg q n; omega
      have hq0 : z q = 0 := z0 _ fun hq => by
        cases hq with
        | start => exact low.2 rfl
        | next hC hn _ => have := arrives hC hn; omega
      have hp1 := z1 _ .start
      have hpq := hwhite rfl z flat
      refine ⟨z, flat, hpq.trans hq0, hq0, hp1, ?_⟩
      have s1 := (sideSum_flat flat).symm.trans (sum z)
      rw [hpq, hq0, hp1] at s1; grind
    constructor
    · intro H v ⟨hv, hv'⟩
      have hvR := (flats_map f R v).mp hv
      have hpq := hwhite rfl _ hvR
      let δ := pairing R (fun n => v (f n)) w₀
      let s := v (f p) - e * δ
      have he : e * e = 1 := by simp only [e]; split <;> grind
      obtain ⟨B, hB⟩ := H (g v s s) ⟨by
        rw [fA]; simp only [gx, gy, gp, gq, gp', gq']
        exact ⟨⟨trivial, hpq⟩, ⟨trivial, hpq.symm⟩, (gR _ _ _).symm.flats hvR⟩, fun z hz => by
        rw [fA] at hz
        let k := z p' - z p
        have ez := back (fun n => z n - k * w₀ n) (by simp only [w2, w4, k]; grind) (by simp only [w3, w5, k]; grind)
        have := hv' (fun n => z n - k * w₀ n) ((flats_map f R _).mpr (by rw [ez]; exact flats_sub k hz.2.2 w1))
        rw [pairing_map, ez, pairing_sub] at this
        rw [qA, (gR _ _ _).pairing (rf z)]
        simp only [gx, gy, gp, gq', s]
        have h1 : pairing R (fun n => v (f n)) z = k * δ := by grind
        rw [h1]; simp only [k]; grind⟩
      rw [mA] at hB
      obtain ⟨h1, h2, h3⟩ := hB
      have eB : (fun n => B (f n)) = B := back B
        (by simp only [Meet, Black, gx, gy, gp, gq, gp', gq'] at h1 h2; cases u <;> simp at h1 h2 <;> grind)
        (by simp only [Meet, Black, gx, gy, gp, gq, gp', gq'] at h1 h2; cases u <;> simp at h1 h2 <;> grind)
      refine ⟨B, (meet_map f R v B).mpr ?_⟩
      rw [eB]; exact (gR _ _ _).meet (rf B) h3
    · intro H v ⟨hv, hv'⟩
      have hvf := (fA v).mp hv
      have h0 : ∀ R : List Coloured, pairing R v (fun _ => (0 : α)) = 0 := fun R => by
        induction R with
        | nil => rfl
        | cons D R ih => simp only [pairing, ih]; grind
      have hpp : v p = v p' := by
        have hz : On R (fun n => if n = x then (1 : α) else if n = y then 1 else 0) fun _ => 0 := by
          intro D hD
          obtain ⟨h1, h2, h3, h4⟩ := hx D hD; obtain ⟨k1, k2, k3, k4⟩ := hy D hD
          simp only [h1, h2, h3, h4, k1, k2, k3, k4, if_false, and_self]
        have := hv' (fun n => if n = x then (1 : α) else if n = y then 1 else 0) (by
          rw [fA]; simp only [hyx, hpx, hqx, hpx', hqx', if_true, if_false]
          exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, hz.symm.flats fun D _ => by simp [White]⟩)
        rw [qA, (rf v).pairing hz, h0] at this
        simp only [hyx, hpx, hqx', if_true, if_false, e] at this
        cases u <;> simp at this <;> grind
      have ev := back v hpp (by grind)
      have up : ∀ z : Nat → α, Flats (R.map (·.map f)) z → Flats A (g z (z (f p)) (z (f p))) := fun z hz => by
        have hzR := (flats_map f R z).mp hz
        have hpq := hwhite rfl _ hzR
        rw [fA]; simp only [gx, gy, gp, gq, gp', gq']
        exact ⟨⟨trivial, hpq⟩, ⟨trivial, hpq.symm⟩, (gR _ _ _).symm.flats hzR⟩
      obtain ⟨B, hB⟩ := H v ⟨(flats_map f R v).mpr (by rw [ev]; exact hvf.2.2), fun z hz => by
        have := hv' _ (up z hz)
        have hpq := hwhite rfl _ ((flats_map f R z).mp hz)
        rw [qA, (rf v).pairing (gR _ _ _)] at this
        simp only [gx, gy, gp, gq'] at this
        rw [pairing_map, ev]; grind⟩
      rw [meet_map, ev] at hB
      -- the two black regions beside the face differ by the right amount
      have gap : e * (v x - v p) = B (f q) - B (f p) := by
        have h1 := pairing_sides hvf.2.2 w1 hB
        rw [sum] at h1
        simp only [w2, w3, w4, w5, hfp, hfq] at h1
        have h2 := hv' (fun n => if n = x then (0 : α) else if n = y then 0 else w₀ n) (by
          rw [fA]; simp only [hyx, hpx, hqx, hpx', hqx', if_true, if_false, w2, w3, w4, w5]
          refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, On.flats (x := w₀) (fun D hD => ?_) w1⟩
          obtain ⟨h1, h2, h3, h4⟩ := hx D hD; obtain ⟨k1, k2, k3, k4⟩ := hy D hD
          simp only [h1, h2, h3, h4, k1, k2, k3, k4, if_false, and_self])
        rw [qA, (rf v).pairing (y' := w₀) (fun D hD => by
          obtain ⟨h1, h2, h3, h4⟩ := hx D hD; obtain ⟨k1, k2, k3, k4⟩ := hy D hD
          simp only [h1, h2, h3, h4, k1, k2, k3, k4, if_false, and_self]), h1] at h2
        simp only [hyx, hpx, hqx', if_true, if_false, w2, w5] at h2
        grind
      refine ⟨g B (B (f q)) (B (f p)), (mA _ _).mpr ⟨?_, ?_, (rf v).meet (gR _ _ _).symm hB⟩⟩ <;>
        simp only [Meet, Black, gx, gy, gp, gq, gp', gq'] <;> simp only [e] at gap <;> cases u <;> simp at gap ⊢ <;> grind

/-! ## Equivalent diagrams -/

/-- For both colourings of the regions. -/
def Filled (α : Type) [Lean.Grind.CommRing α] (d : Diagram) : Prop := ∀ A, Sees A d → Coherent A → Fill α A

omit [Lean.Grind.CommRing α] in
theorem flip_fresh_blacks {R : List Coloured} {v : Nat → α} {w o : Bool} (h : ∀ C ∈ flipAll w o R, Black C v) :
    ∀ x ∈ corners (!w) R, v x.1 = v x.2 := by
  intro x hx
  obtain ⟨C, hC, hx⟩ := List.mem_flatMap.mp hx
  have := h (C.flip w o) (List.mem_map_of_mem hC)
  simp only [Black, Coloured.flip] at this
  cases hw : C.white <;> cases w <;> simp [hw] at hx this <;> rcases hx with rfl | rfl <;> simp_all

omit [Lean.Grind.CommRing α] in
theorem flip_fresh_whites {R : List Coloured} {v : Nat → α} {w o : Bool} (h : Flats (flipAll w o R) v) :
    ∀ x ∈ corners w R, v x.1 = v x.2 := by
  intro x hx
  obtain ⟨C, hC, hx⟩ := List.mem_flatMap.mp hx
  have := h (C.flip w o) (List.mem_map_of_mem hC)
  simp only [White, Coloured.flip] at this
  cases hw : C.white <;> cases w <;> simp [hw] at hx this <;> rcases hx with rfl | rfl <;> simp_all

theorem along_path {β : Type} {v : Nat → β} {pairs : List (Nat × Nat)} (h : ∀ x ∈ pairs, v x.1 = v x.2) :
    ∀ (x : Nat) (L : List Nat), isPath pairs (x :: L) = true → ∀ y ∈ x :: L, v y = v x
  | x, [], _, y, hy => by simp at hy; rw [hy]
  | x, z :: L, hp, y, hy => by
    simp only [isPath, Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hp
    have hz : v z = v x := by
      rcases hp.1 with h1 | h1
      · exact (h _ h1).symm
      · exact h _ h1
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · rw [along_path h z L hp.2 y hy, hz]

/-- A move keeps `Fill`, for both colourings. -/
def Keeps (α : Type) [Lean.Grind.CommRing α] (P : List Coloured) (d : Diagram) : Prop :=
  ∃ A, Sees A d ∧ ∀ e o, Coherent (flipAll e o A) ∧ (Fill α (flipAll e o P) ↔ Fill α (flipAll e o A))

theorem keeps_kink {P : List Coloured} {d e : Diagram} {i r : Nat} (hP : Fits P d) (h : applyMove d (.r1 i r) = some e) :
    Keeps α P e := by
  obtain ⟨c, x, p, q, hc, hr, hj⟩ := inv_r1 h
  obtain ⟨C, hC, hl, _⟩ := plain_get hP.plain hc
  let D := turns r C
  let R := P.eraseIdx i
  have hD : D.lab = (x, x, p, q) := by rw [turns_lab, hl, hr]
  obtain ⟨ha, hb, hc', hd⟩ := lab_eq hD
  have same : Same P (D :: R) := .trans (.perm (perm_eraseIdx P i C hC)) (same_turns r C R)
  have hocc : occ x (D :: R) ≤ 2 := by rw [occ_turns, ← occ_perm (perm_eraseIdx P i C hC)]; exact hP.twice x
  have h0 := occ_nonneg x R
  rw [occ_cons, ha, hb, hc', hd, ind_self] at hocc
  have n1 := ind_nonneg p x; have n2 := ind_nonneg q x
  have hpx : p ≠ x := fun e => by have := ind_eq e; omega
  have hqx : q ≠ x := fun e => by have := ind_eq e; omega
  have hf : Fresh R x := fresh_of_occ (by omega)
  refine ⟨R.map (·.map fun n => if n = q then p else n), ⟨_, .refl _, join_plain (erase_plain hP.plain i) hj⟩, fun ε o => ?_⟩
  have hs : Same (flipAll ε o P) (D.flip ε o :: flipAll ε o R) := same.flip ε o
  rw [flip_map]
  have hco := hs.coherent.mp (flip_coherent hP.coherent ε o)
  refine ⟨(kink (C := D.flip ε o) (R := flipAll ε o R) (f := fun n => if n = q then p else n)
    ha hb hc' hd (fresh_flip hf ε o) hpx hqx (fun n hn => by simp [hn]) (by simp) hco).1, ?_⟩
  exact hs.fill.trans (fill_kink (C := D.flip ε o) (R := flipAll ε o R) (f := fun n => if n = q then p else n)
    ha hb hc' hd (fresh_flip hf ε o) hpx hqx (fun n hn => by simp [hn]) (by simp))

theorem keeps_triangle {P : List Coloured} {d e : Diagram} {i r j s k t : Nat} (hP : Fits P d)
    (h : applyMove d (.r3 i r j s k t) = some e) : Keeps α P e := by
  obtain ⟨Q, R, A, B, C, x, y, z, a, a', b, b', c, c', same, sameQ, hQ, lA, lB, lC, hocc, hm⟩ := triangle_parts hP h
  refine ⟨Q, ⟨Q, .refl _, hQ⟩, fun ε o => ?_⟩
  have f1 : Same (flipAll ε o P) (A.flip ε o :: B.flip ε o :: C.flip ε o :: flipAll ε o R) := same.flip ε o
  have f2 : Same (flipAll ε o Q) ((A.passed c' b).flip ε o :: (B.passed a' c).flip ε o :: (C.passed b' a).flip ε o :: flipAll ε o R) :=
    sameQ.flip ε o
  rw [passed_flip, passed_flip, passed_flip] at f2
  suffices h : Coherent ((A.flip ε o).passed c' b :: (B.flip ε o).passed a' c :: (C.flip ε o).passed b' a :: flipAll ε o R) ∧
      (Fill α (A.flip ε o :: B.flip ε o :: C.flip ε o :: flipAll ε o R) ↔
        Fill α ((A.flip ε o).passed c' b :: (B.flip ε o).passed a' c :: (C.flip ε o).passed b' a :: flipAll ε o R)) from
    ⟨f2.coherent.mpr h.1, f1.fill.trans (h.2.trans f2.fill.symm)⟩
  have hco := f1.coherent.mp (flip_coherent hP.coherent ε o)
  have foc : ∀ n, occ n (A.flip ε o :: B.flip ε o :: C.flip ε o :: flipAll ε o R) ≤ 2 := by
    intro n
    have e : ∀ S : List Coloured, occ n (flipAll ε o S) = occ n S := by
      intro S; induction S with
      | nil => rfl
      | cons D S ih =>
        have : flipAll ε o (D :: S) = D.flip ε o :: flipAll ε o S := rfl
        rw [this, occ_cons, occ_cons, ih]; rfl
    have := hocc n; rw [← e] at this; exact this
  have lA' : (A.flip ε o).lab = _ := lA
  have lB' : (B.flip ε o).lab = _ := lB
  have lC' : (C.flip ε o).lab = _ := lC
  have hm' : Mixed (A.flip ε o).under (B.flip ε o).under (C.flip ε o).under := hm
  generalize A.flip ε o = A at *
  generalize B.flip ε o = B at *
  generalize C.flip ε o = C at *
  generalize flipAll ε o R = R at *
  exact ⟨(triangle_flipped lA' lB' lC' foc hm' hco).1, fill_triangle lA' lB' lC' foc hm' hco⟩

theorem keeps_bigon {L : Layout} {path : List Nat} {d e : Diagram} {i r j s : Nat} (hP : Fits (paint d L.bits) d)
    (hk : keepsTogether d L path (.r2 i r j s) = true) (h : applyMove d (.r2 i r j s) = some e) : Keeps α (paint d L.bits) e := by
  obtain ⟨c, c', x, y, p, q, p', q', hc, hc', hr, hs, hij, hpar, hj, _⟩ := inv_r2 h
  generalize hPd : paint d L.bits = P at hP
  obtain ⟨C, hC, hl, hu⟩ := plain_get hP.plain hc
  obtain ⟨C', hC', hl', hu'⟩ := plain_get hP.plain hc'
  let R := (P.eraseIdx (max i j)).eraseIdx (min i j)
  have hperm : P.Perm (C :: C' :: R) := by
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · have e1 : max i j = j := by omega
      have e2 : min i j = i := by omega
      have := perm_eraseIdx (P.eraseIdx j) i C (by rw [List.getElem?_eraseIdx_of_lt hlt, hC])
      simp only [R, e1, e2]
      exact (perm_eraseIdx P j C' hC').trans ((this.cons C').trans (.swap _ _ _))
    · have e1 : max i j = i := by omega
      have e2 : min i j = j := by omega
      have := perm_eraseIdx (P.eraseIdx i) j C' (by rw [List.getElem?_eraseIdx_of_lt hlt, hC'])
      simp only [R, e1, e2]
      exact (perm_eraseIdx P i C hC).trans (this.cons C)
  let D := turns r C
  let D' := turns s C'
  have hD : D.lab = (x, y, p, q) := by rw [turns_lab, hl, hr]
  have hD' : D'.lab = (y, x, q', p') := by rw [turns_lab, hl', hs]
  have same : Same P (D :: D' :: R) := .trans (.perm hperm) (.trans (same_turns r C _) ((same_turns s C' R).cons D))
  have hocc : ∀ n, occ n (D :: D' :: R) ≤ 2 := by
    intro n
    have h1 : occ n (D :: D' :: R) = occ n (D' :: D :: R) := occ_perm (.swap _ _ _) n
    have h2 : occ n (C' :: D :: R) = occ n (D :: C' :: R) := occ_perm (.swap _ _ _) n
    rw [h1, occ_turns, h2, occ_turns, ← occ_perm hperm]; exact hP.twice n
  obtain ⟨ha, hb, hc1, hd⟩ := lab_eq hD
  obtain ⟨ha', hb', hc1', hd'⟩ := lab_eq hD'
  have nn := ind_nonneg
  have two : ∀ n, ind x n + ind y n + ind p n + ind q n + (ind y n + ind x n + ind q' n + ind p' n + occ n R) ≤ 2 := by
    intro n; have := hocc n
    rwa [occ_cons, occ_cons, ha, hb, hc1, hd, ha', hb', hc1', hd'] at this
  have ox := two x; have oy := two y
  rw [ind_self] at ox oy
  have nx := occ_nonneg x R; have ny := occ_nonneg y R
  have a1 := nn y x; have a2 := nn p x; have a3 := nn q x; have a4 := nn q' x; have a5 := nn p' x
  have b1 := nn x y; have b2 := nn p y; have b3 := nn q y; have b4 := nn q' y; have b5 := nn p' y
  have hxy : x ≠ y := fun e => by have := ind_eq e; omega
  have hpx : p ≠ x := fun e => by have := ind_eq e; omega
  have hqx : q ≠ x := fun e => by have := ind_eq e; omega
  have hpx' : p' ≠ x := fun e => by have := ind_eq e; omega
  have hqx' : q' ≠ x := fun e => by have := ind_eq e; omega
  have hpy : p ≠ y := fun e => by have := ind_eq e; omega
  have hqy : q ≠ y := fun e => by have := ind_eq e; omega
  have hpy' : p' ≠ y := fun e => by have := ind_eq e; omega
  have hqy' : q' ≠ y := fun e => by have := ind_eq e; omega
  have fx : Fresh R x := fresh_of_occ (by omega)
  have fy : Fresh R y := fresh_of_occ (by omega)
  let q₁ := if q = p' then p else q
  let q₂ := if q' = p' then p else q'
  let f₁ : Nat → Nat := fun n => if n = p' then p else n
  let f₂ : Nat → Nat := fun n => if n = q₂ then q₁ else n
  have hplain : Plain ((R.map (·.map f₁)).map (·.map f₂)) e := by
    refine join_plain (d := rename p' p ((d.eraseIdx (max i j)).eraseIdx (min i j))) ?_ hj
    have := map_plain (erase_plain (erase_plain hP.plain (max i j)) (min i j)) f₁
    simpa only [rename, beq_iff_eq, f₁] using this
  have hcomp : (R.map (·.map f₁)).map (·.map f₂) = R.map (·.map fun n => f₂ (f₁ n)) := by simp only [List.map_map]; rfl
  rw [hcomp] at hplain
  -- the path round the region
  have hpath : ∀ {β : Type} (v : Nat → β), (∀ x ∈ corners (C.white == (r % 2 == 0)) R, v x.1 = v x.2) → v p = v q := by
    intro β v hv
    simp only [keepsTogether, hPd, hC, Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨hhead, hlast⟩, hpath⟩ := hk
    rw [(edge_rot hc r).1, hr] at hhead
    rw [(edge_rot hc r).2, hr] at hlast
    cases path with
    | nil => simp at hhead
    | cons z Z =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact (along_path hv z Z hpath q (List.mem_of_getLast? hlast)).symm
  have hwD : D.white = (C.white == (r % 2 == 0)) := turns_white r C
  refine ⟨_, ⟨_, .refl _, hplain⟩, fun ε o => ?_⟩
  have hs' : Same (flipAll ε o P) (D.flip ε o :: D'.flip ε o :: flipAll ε o R) := same.flip ε o
  have hco := hs'.coherent.mp (flip_coherent hP.coherent ε o)
  have huu : D'.under = !D.under := by
    rw [turns_under, turns_under, hu, hu']
    have h1 : (s % 2 == 0) = !(r % 2 == 0) := by
      rcases Nat.mod_two_eq_zero_or_one r with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one s with h' | h' <;> simp [h, h'] <;> omega
    rw [h1]; cases (r % 2 == 0) <;> rfl
  have eD : D.flip ε o = ⟨x, y, p, q, D.under, (D.flip ε o).white, (D.flip ε o).ac, (D.flip ε o).bd⟩ := by
    rw [← ha, ← hb, ← hc1, ← hd]; rfl
  have eD' : D'.flip ε o = ⟨y, x, q', p', !D.under, (D'.flip ε o).white, (D'.flip ε o).ac, (D'.flip ε o).bd⟩ := by
    rw [← ha', ← hb', ← hc1', ← hd', ← huu]; rfl
  have foc : ∀ n, occ n (D.flip ε o :: D'.flip ε o :: flipAll ε o R) ≤ 2 := by
    intro n
    have e : ∀ S : List Coloured, occ n (flipAll ε o S) = occ n S := by
      intro S; induction S with
      | nil => rfl
      | cons D S ih =>
        have : flipAll ε o (D :: S) = D.flip ε o :: flipAll ε o S := rfl
        rw [this, occ_cons, occ_cons, ih]; rfl
    have := hocc n; rw [← e] at this; exact this
  have hwf : (D.flip ε o).white = (D.white == ε) := rfl
  rw [eD, eD'] at hs' hco foc
  have hback : ∀ {β : Type} (v : Nat → β), v p = v p' → v q = v q' → ∀ n, v (f₂ (f₁ n)) = v n := by
    intro β v h1 h2 n
    have a1 : ∀ m, v (f₁ m) = v m := by
      intro m; simp only [f₁]; split
      · next hm => rw [hm, h1]
      · rfl
    have a2 : v q₁ = v q := a1 q
    have a3 : v q₂ = v q' := a1 q'
    have a4 : ∀ m, v (f₂ m) = v m := by
      intro m; simp only [f₂]; split
      · next hm => rw [hm, a2, a3, h2]
      · rfl
    rw [a4, a1]
  have hf1 : f₂ (f₁ p') = f₂ (f₁ p) := by simp only [f₁, if_true]; congr 1; split <;> rfl
  have hf2 : f₂ (f₁ q') = f₂ (f₁ q) := by
    simp only [f₁, f₂]; show (if q₂ = q₂ then q₁ else q₂) = if q₁ = q₂ then q₁ else q₁; simp
  have co := (bigon (f := fun n => f₂ (f₁ n)) (fresh_flip fx ε o) (fresh_flip fy ε o) hxy
    ⟨hpx, hpy⟩ ⟨hqx, hqy⟩ ⟨hpx', hpy'⟩ ⟨hqx', hqy'⟩ hf1 hf2 hback
    (fun hw v hv => hpath v (by
      have : (C.white == (r % 2 == 0)) = ε := by rw [← hwD]; rw [hwf] at hw; simpa using hw
      rw [this]; exact corners_const hv)) hco).1
  have k := fill_bigon (α := α) (f := fun n => f₂ (f₁ n)) (fresh_flip fx ε o) (fresh_flip fy ε o) hxy
    ⟨hpx, hpy⟩ ⟨hqx, hqy⟩ ⟨hpx', hpy'⟩ ⟨hqx', hqy'⟩
    hf1 hf2
    hback
    (fun hw v hv => hpath v (by
      have : (C.white == (r % 2 == 0)) = ε := by rw [← hwD]; rw [hwf] at hw; simpa using hw
      rw [this]; exact flip_fresh_whites hv))
    (fun hw v hv => hpath v (by
      have : (C.white == (r % 2 == 0)) = !ε := by rw [← hwD]; rw [hwf] at hw; revert hw; cases D.white <;> cases ε <;> simp
      rw [this]; exact flip_fresh_blacks hv)) foc hco
  rw [flip_map]
  exact ⟨co, hs'.fill.trans k⟩

/-- Every coloured version of `d` has a partner over `e` for which `Fill` says the same. -/
def Fills (α : Type) [Lean.Grind.CommRing α] (d e : Diagram) : Prop :=
  ∀ A, Sees A d → Coherent A → ∃ B, Sees B e ∧ Coherent B ∧ (Fill α A ↔ Fill α B)

theorem fills_step {d e : Diagram} {m : Move} {L L' : Layout} {path : List Nat} (hd : L.fits d = true) (he : L'.fits e = true)
    (hk : keepsTogether d L path m = true) (h : applyMove d m = some e) : Fills α d e ∧ Fills α e d := by
  have hP := fits_spec hd
  have hP' := fits_spec he
  obtain ⟨Q, hQ, hc⟩ : Keeps α (paint d L.bits) e := by
    cases m with
    | r1 i r => exact keeps_kink hP h
    | r2 i r j s => exact keeps_bigon hP hk h
    | r3 i r j s k t => exact keeps_triangle hP h
  constructor
  · intro A hA hcA
    obtain ⟨ε, o, hs⟩ := canonical hP hA hcA
    exact ⟨_, hQ.flip ε o, (hc ε o).1, hs.fill.trans (hc ε o).2⟩
  · intro A hA hcA
    obtain ⟨ε, o, hs⟩ := canonical hP' hA hcA
    have hcQ : Coherent Q := by have := (hc true true).1; rwa [flip_true] at this
    obtain ⟨ε₀, o₀, hs₀⟩ := canonical hP' hQ hcQ
    have h1 := hs₀.flip (ε₀ == ε) (o₀ == o)
    have e1 : (flipAll ε₀ o₀ (paint e L'.bits)).map (·.flip (ε₀ == ε) (o₀ == o)) = flipAll ε o (paint e L'.bits) := by
      have := flip_flip ε₀ o₀ (ε₀ == ε) (o₀ == o) (paint e L'.bits)
      rw [show (ε₀ == (ε₀ == ε)) = ε by cases ε₀ <;> cases ε <;> rfl,
        show (o₀ == (o₀ == o)) = o by cases o₀ <;> cases o <;> rfl] at this
      exact this
    rw [e1] at h1
    exact ⟨_, ⟨_, .refl _, hP.plain.flip _ _⟩, flip_coherent hP.coherent _ _,
      hs.fill.trans (h1.fill.symm.trans (hc (ε₀ == ε) (o₀ == o)).2.symm)⟩

theorem fill_map {A : List Coloured} {f g : Nat → Nat}
    (h : ∀ C ∈ A, g (f C.a) = C.a ∧ g (f C.b) = C.b ∧ g (f C.c) = C.c ∧ g (f C.d) = C.d) :
    Fill α A ↔ Fill α (A.map (·.map f)) := by
  have ag : ∀ v : Nat → α, On A (fun n => v (g (f n))) v := fun v C hC => by
    obtain ⟨h1, h2, h3, h4⟩ := h C hC; simp [h1, h2, h3, h4]
  constructor
  · intro H x ⟨hx, hx'⟩
    obtain ⟨B, hB⟩ := H (fun n => x (f n)) ⟨(flats_map f A x).mp hx, fun y hy => by
      have := hx' (fun n => y (g n)) ((flats_map f A _).mpr ((ag y).symm.flats hy))
      rw [pairing_map] at this
      rw [← this]; exact (On.refl A _).pairing (ag y).symm⟩
    exact ⟨fun n => B (g n), (meet_map f A x _).mpr ((On.refl A _).meet (ag B).symm hB)⟩
  · intro H x ⟨hx, hx'⟩
    obtain ⟨B, hB⟩ := H (fun n => x (g n)) ⟨(flats_map f A _).mpr ((ag x).symm.flats hx), fun y hy => by
      rw [pairing_map]
      rw [(ag x).pairing (On.refl A _)]; exact hx' _ ((flats_map f A y).mp hy)⟩
    exact ⟨fun n => B (f n), (ag x).meet (On.refl A _) ((meet_map f A _ B).mp hB)⟩

theorem fills_map {d : Diagram} {f g : Nat → Nat} (h : ∀ n ∈ labels d, g (f n) = n) : Fills α d (mapLabels f d) := by
  intro A ⟨B, hs, hB⟩ hc
  refine ⟨B.map (·.map f), ⟨_, .refl _, map_plain hB f⟩, coherent_map fun k => (hs.coherent.mp hc) _, ?_⟩
  refine hs.fill.trans (fill_map (g := g) fun C hC => ?_)
  obtain ⟨h1, h2, h3, h4⟩ := mem_labels hB hC
  exact ⟨h _ h1, h _ h2, h _ h3, h _ h4⟩

theorem fills_of_sees {d e : Diagram} (h : ∀ A, Plain A d → ∃ B, Same A B ∧ Plain B e) : Fills α d e := fun _ ⟨B, hs, hB⟩ hc =>
  let ⟨C, h1, h2⟩ := h B hB
  ⟨C, ⟨C, .refl _, h2⟩, (Same.trans hs h1).coherent.mp hc, (Same.trans hs h1).fill⟩

theorem Fills.trans {d e f : Diagram} (h : Fills α d e) (h' : Fills α e f) : Fills α d f := fun A hA hc =>
  let ⟨B, hB, hcB, h1⟩ := h A hA hc
  let ⟨C, hC, hcC, h2⟩ := h' B hB hcB
  ⟨C, hC, hcC, h1.trans h2⟩

theorem fills_relabel {d e : Diagram} {w : List (Nat × Nat)} (h : sameDiagram d e w = true) : Fills α d e ∧ Fills α e d := by
  obtain ⟨f, k, g, p1, hhalf, hk, hg, h1, h2⟩ := relabel_parts h
  have half := half_turn_list f (w := w) hhalf
  have m1 : Fills α d (w.map fun x => f x.1) := fills_of_sees fun A hA =>
    let ⟨B, h1, h2⟩ := lift_perm (A := A) p1.symm hA; ⟨B, .perm h1, h2⟩
  have m1' : Fills α (w.map fun x => f x.1) d := fills_of_sees fun A hA =>
    let ⟨B, h1, h2⟩ := lift_perm (A := A) p1 hA; ⟨B, .perm h1, h2⟩
  have m3 := fills_map (α := α) h1
  have m3' := fills_map (α := α) h2
  rw [← hk] at m3
  rw [← hg] at m3'
  exact ⟨m1.trans ((fills_of_sees half.1).trans m3), m3'.trans ((fills_of_sees half.2).trans m1')⟩

theorem fills_equivalent {d e : Diagram} (h : Equivalent d e) : Fills α d e ∧ Fills α e d := by
  induction h with
  | refl d => exact ⟨fun A hA hc => ⟨A, hA, hc, .rfl⟩, fun A hA hc => ⟨A, hA, hc, .rfl⟩⟩
  | move m L L' path hd he hk h => exact fills_step hd he hk h
  | relabel w h => exact fills_relabel h
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ h1 h2 => exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- Every diagram of the unknot has the property. -/
theorem fill_of_unknots {d : Diagram} {n : Nat} (h : Unknots d n) :
    n = 0 → ∀ A, Sees A d → Coherent A → Fill α A := by
  induction h with
  | round n =>
    intro _ A ⟨B, h1, h2⟩ _
    have : B = [] := by have := h2.1; simpa using this
    subst this
    exact h1.fill.mpr fun x _ => ⟨x, fun C hC => by simp at hC⟩
  | equivalent he _ ih =>
    intro h0 A hA hc
    obtain ⟨B, h1, h2, h3⟩ := (fills_equivalent (α := α) he).1 A hA hc
    exact h3.mpr (ih h0 B h1 h2)
  | change i _ _ => exact fun h0 => absurd h0 (by omega)

/-- **For a diagram of the unknot, whatever the Goeritz form kills is constant.** -/
theorem killed_even {d : Diagram} {A : List Coloured} (h : Unknots d 0) (hA : Plain A d) (hc : Coherent A) {x : Nat → α}
    (hx : Killed A x) : ∃ v, Even x v A := by
  obtain ⟨B, hB⟩ := fill_of_unknots (α := α) h rfl A ⟨A, .refl _, hA⟩ hc x hx
  have dull := dull_of_unknots (α := α) h rfl A hA
  obtain ⟨v, hv⟩ := dull (fun n => x n + B n) fun C hC => by
    have h1 := hB C hC; have h2 := hx.1 C hC
    rcases C with ⟨a, b, c, d, u, w, o, p⟩
    cases u <;> cases w <;> simp [Meet, Black, White, Meets] at h1 h2 ⊢ <;> constructor <;> grind
  refine dull x fun C hC => ?_
  have h1 := hB C hC; have h2 := hx.1 C hC; have h3 := hv C hC
  rcases C with ⟨a, b, c, d, u, w, o, p⟩
  cases u <;> cases w <;> simp [Meet, Black, White, Meets] at h1 h2 h3 ⊢ <;> constructor <;> grind

end KnotCert
