import KnotCert.Evaluate

/-!
# Showing that a knot is knotted

Fox's colourings: give every edge a value in a ring, so that the over strand keeps
its value at a crossing and the values of the two under edges add up to twice it.
The round unknot has only constant colourings, and Reidemeister moves preserve
that property. So a diagram with another colouring needs at least one crossing change.
-/

namespace KnotCert

variable {α : Type} [Lean.Grind.CommRing α]

/-- The rule at a crossing with values `a`, `b`, `c`, `d` in order. -/
def Meets (under : Bool) (a b c d : α) : Prop :=
  if under then b = d ∧ a + c = b + b else a = c ∧ b + d = a + a

def Tints (f : Nat → α) (A : List Coloured) : Prop :=
  ∀ C ∈ A, Meets C.under (f C.a) (f C.b) (f C.c) (f C.d)

def Even (f : Nat → α) (v : α) (A : List Coloured) : Prop :=
  ∀ C ∈ A, f C.a = v ∧ f C.b = v ∧ f C.c = v ∧ f C.d = v

/-- All colourings are constant. -/
def Dull (α : Type) [Lean.Grind.CommRing α] (A : List Coloured) : Prop :=
  ∀ f : Nat → α, Tints f A → ∃ v, Even f v A

theorem tints_cons {f : Nat → α} {C : Coloured} {R : List Coloured} : Tints f (C :: R) ↔
    Meets C.under (f C.a) (f C.b) (f C.c) (f C.d) ∧ Tints f R := by simp [Tints]

omit [Lean.Grind.CommRing α] in
theorem even_cons {f : Nat → α} {v : α} {C : Coloured} {R : List Coloured} : Even f v (C :: R) ↔
    (f C.a = v ∧ f C.b = v ∧ f C.c = v ∧ f C.d = v) ∧ Even f v R := by simp [Even]

theorem meets_turn {u : Bool} {a b c d : α} : Meets (!u) b c d a ↔ Meets u a b c d := by
  cases u <;> simp only [Meets, Bool.not_true, Bool.not_false, if_true, if_false,
    Bool.false_eq_true] <;> constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> grind

theorem Same.tints {A B} (h : Same A B) (f : Nat → α) : Tints f A ↔ Tints f B := by
  induction h with
  | perm h => exact ⟨fun H C hC => H C (h.mem_iff.mpr hC), fun H C hC => H C (h.mem_iff.mp hC)⟩
  | turn C R => rw [tints_cons, tints_cons]; exact and_congr meets_turn.symm .rfl
  | trans _ _ h1 h2 => exact h1.trans h2

omit [Lean.Grind.CommRing α] in
theorem Same.even {A B} (h : Same A B) (f : Nat → α) (v : α) : Even f v A ↔ Even f v B := by
  induction h with
  | perm h => exact ⟨fun H C hC => H C (h.mem_iff.mpr hC), fun H C hC => H C (h.mem_iff.mp hC)⟩
  | turn C R =>
    rw [even_cons, even_cons]
    refine and_congr ?_ .rfl
    simp only [Coloured.turn]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩
  | trans _ _ h1 h2 => exact h1.trans h2

theorem Same.dull {A B} (h : Same A B) : Dull α A ↔ Dull α B := by
  simp only [Dull, h.tints, h.even]

theorem tints_map (f : Nat → α) (g : Nat → Nat) (A : List Coloured) :
    Tints f (A.map (·.map g)) ↔ Tints (fun n => f (g n)) A := by
  simp [Tints, Coloured.map]

omit [Lean.Grind.CommRing α] in
theorem even_map (f : Nat → α) (g : Nat → Nat) (v : α) (A : List Coloured) :
    Even f v (A.map (·.map g)) ↔ Even (fun n => f (g n)) v A := by
  simp [Even, Coloured.map]

theorem tints_fresh {f f' : Nat → α} {A : List Coloured} (h : ∀ C ∈ A, f C.a = f' C.a ∧
    f C.b = f' C.b ∧ f C.c = f' C.c ∧ f C.d = f' C.d) : Tints f A ↔ Tints f' A := by
  constructor <;> intro H C hC <;> have := H C hC <;> obtain ⟨h1, h2, h3, h4⟩ := h C hC
  · rwa [h1, h2, h3, h4] at this
  · rwa [← h1, ← h2, ← h3, ← h4] at this

omit [Lean.Grind.CommRing α] in
theorem even_fresh {f f' : Nat → α} {v : α} {A : List Coloured} (h : ∀ C ∈ A, f C.a = f' C.a ∧
    f C.b = f' C.b ∧ f C.c = f' C.c ∧ f C.d = f' C.d) : Even f v A ↔ Even f' v A := by
  constructor <;> intro H C hC <;> have := H C hC <;> obtain ⟨h1, h2, h3, h4⟩ := h C hC
  · rwa [h1, h2, h3, h4] at this
  · rwa [← h1, ← h2, ← h3, ← h4] at this

/-! ## Every edge has two ends -/

theorem ends_even {A : List Coloured} (h : Coherent A) (n : Nat) : occ n A % 2 = 0 := by
  have key : ∀ A : List Coloured, ∃ k, total (·.sides (at_ n)) A = occ n A + 2 * k := by
    intro A
    induction A with
    | nil => exact ⟨0, rfl⟩
    | cons C R ih =>
      obtain ⟨k, hk⟩ := ih
      have e1 : total (·.sides (at_ n)) (C :: R) = C.sides (at_ n) + total (·.sides (at_ n)) R := rfl
      rw [e1, hk, occ_cons]
      have e2 : ∀ m, at_ n m = ind m n := fun m => rfl
      simp only [Coloured.sides, e2]
      cases C.white
      · exact ⟨k - ind C.a n - ind C.c n, by simp only [sg]; simp; omega⟩
      · exact ⟨k - ind C.b n - ind C.d n, by simp only [sg]; simp; omega⟩
  obtain ⟨k, hk⟩ := key A
  rw [(h (at_ n)).1] at hk; omega

omit [Lean.Grind.CommRing α] in
theorem value_of_occ {f : Nat → α} {v : α} {n : Nat} {A : List Coloured} (h : Even f v A)
    (hn : 0 < occ n A) : f n = v := by
  induction A with
  | nil => exact absurd hn (by simp [occ, total])
  | cons C R ih =>
    rw [even_cons] at h
    rw [occ_cons] at hn
    simp only [ind] at hn
    by_cases h1 : C.a = n; · rw [← h1]; exact h.1.1
    by_cases h2 : C.b = n; · rw [← h2]; exact h.1.2.1
    by_cases h3 : C.c = n; · rw [← h3]; exact h.1.2.2.1
    by_cases h4 : C.d = n; · rw [← h4]; exact h.1.2.2.2
    exact ih h.2 (by simp only [h1, h2, h3, h4, if_false] at hn; omega)

/-! ## The moves -/

theorem dull_kink {D : Coloured} {R : List Coloured} {x p q : Nat} (hD : D.lab = (x, x, p, q))
    (hocc : ∀ n, occ n (D :: R) ≤ 2) (heven : ∀ n, occ n (D :: R) % 2 = 0)
    (hpq : p = q → R = []) :
    Dull α (D :: R) ↔ Dull α (R.map (·.map fun n => if n = q then p else n)) := by
  rcases D with ⟨a₀, a, c, d, u, w, o, o'⟩
  simp only [Coloured.lab, Prod.mk.injEq] at hD
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hD
  simp only [occ_cons] at hocc heven
  have hx := hocc a
  rw [ind_self] at hx
  have n1 := ind_nonneg c a; have n2 := ind_nonneg d a; have n3 := occ_nonneg a R
  have hpx : c ≠ a := by intro e; have := ind_eq e; omega
  have hqx : d ≠ a := by intro e; have := ind_eq e; omega
  have fx : Fresh R a := fresh_of_occ (by omega)
  constructor
  · intro h f hf
    rw [tints_map] at hf
    let f' : Nat → α := fun n => if n = a then f c else f (if n = d then c else n)
    have ag : ∀ C ∈ R, f' C.a = f (if C.a = d then c else C.a) ∧ f' C.b = f (if C.b = d then c else C.b) ∧
        f' C.c = f (if C.c = d then c else C.c) ∧ f' C.d = f (if C.d = d then c else C.d) := by
      intro C hC
      obtain ⟨h1, h2, h3, h4⟩ := fx C hC
      simp only [f', h1, h2, h3, h4, if_false]; exact ⟨trivial, trivial, trivial, trivial⟩
    have vp : f' c = f c := by simp only [f', hpx, if_false]; split <;> rfl
    have vq : f' d = f c := by simp only [f', hqx, if_false, if_true]
    have va : f' a = f c := by simp only [f', if_true]
    obtain ⟨v, hv⟩ := h f' (tints_cons.mpr ⟨by
      simp only [vp, vq, va, Meets]; split <;> simp, (tints_fresh ag).mpr hf⟩)
    exact ⟨v, (even_map ..).mpr ((even_fresh ag).mp (even_cons.mp hv).2)⟩
  · intro h f hf
    obtain ⟨h1, h2⟩ := tints_cons.mp hf
    have e1 : f c = f a ∧ f d = f a := by
      simp only [Meets] at h1; split at h1 <;> constructor <;> grind
    have ag : ∀ C ∈ R, f (if C.a = d then c else C.a) = f C.a ∧ f (if C.b = d then c else C.b) = f C.b ∧
        f (if C.c = d then c else C.c) = f C.c ∧ f (if C.d = d then c else C.d) = f C.d := by
      have : ∀ n, f (if n = d then c else n) = f n := by
        intro n; split
        · next e => rw [e, e1.1, e1.2]
        · rfl
      exact fun C _ => ⟨this _, this _, this _, this _⟩
    cases R with
    | nil => exact ⟨f a, even_cons.mpr ⟨⟨rfl, rfl, e1.1, e1.2⟩, by simp [Even]⟩⟩
    | cons E R =>
      obtain ⟨v, hv⟩ := h f ((tints_map ..).mpr ((tints_fresh ag).mpr h2))
      have hv := (even_fresh ag).mp ((even_map ..).mp hv)
      have hcd : c ≠ d := fun e => by have := hpq e; simp at this
      have hc := heven c
      rw [ind_self] at hc
      have z1 : ind a c = 0 := by simp [ind, hpx.symm]
      have z2 : ind d c = 0 := by simp [ind, hcd.symm]
      have n4 := occ_nonneg c (E :: R)
      have vc := value_of_occ hv (n := c) (by omega)
      have va : f a = v := by rw [← e1.1, vc]
      exact ⟨v, even_cons.mpr ⟨⟨va, va, vc, by rw [e1.2, va]⟩, hv⟩⟩

theorem dull_bigon {D D' : Coloured} {R : List Coloured} {x y p q p' q' : Nat}
    (hD : D.lab = (x, y, p, q)) (hD' : D'.lab = (y, x, q', p')) (hu : D'.under = !D.under)
    (hocc : ∀ n, occ n (D :: D' :: R) ≤ 2) (heven : ∀ n, occ n (D :: D' :: R) % 2 = 0)
    (hp : p ≠ p') {q₁ q₂ : Nat} (h₁ : q₁ = if q = p' then p else q)
    (h₂ : q₂ = if q' = p' then p else q') (h12 : q₁ = q₂ → R = []) :
    Dull α (D :: D' :: R) ↔ Dull α (R.map (·.map fun n =>
      if (if n = p' then p else n) = q₂ then q₁ else if n = p' then p else n)) := by
  rcases D with ⟨a, b, c, d, u, w, o, o'⟩
  rcases D' with ⟨a', b', c', d', u', w', o₁, o₂⟩
  simp only [Coloured.lab, Prod.mk.injEq] at hD hD' hu
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hD
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hD'
  subst hu
  simp only [occ_cons] at hocc heven
  have nn := ind_nonneg
  have hx := hocc b'; have hy := hocc a'
  rw [ind_self] at hx hy
  have x1 := nn a' b'; have x2 := nn c b'; have x3 := nn d b'; have x4 := nn c' b'
  have x5 := nn d' b'; have x6 := occ_nonneg b' R
  have y1 := nn b' a'; have y2 := nn c a'; have y3 := nn d a'; have y4 := nn c' a'
  have y5 := nn d' a'; have y6 := occ_nonneg a' R
  have hyx : a' ≠ b' := by intro e; have := ind_eq e; omega
  have hcx : c ≠ b' := by intro e; have := ind_eq e; omega
  have hdx : d ≠ b' := by intro e; have := ind_eq e; omega
  have hcx' : c' ≠ b' := by intro e; have := ind_eq e; omega
  have hdx' : d' ≠ b' := by intro e; have := ind_eq e; omega
  have hcy : c ≠ a' := by intro e; have := ind_eq e; omega
  have hdy : d ≠ a' := by intro e; have := ind_eq e; omega
  have hcy' : c' ≠ a' := by intro e; have := ind_eq e; omega
  have hdy' : d' ≠ a' := by intro e; have := ind_eq e; omega
  have fx : Fresh R b' := fresh_of_occ (by omega)
  have fy : Fresh R a' := fresh_of_occ (by omega)
  let g : Nat → Nat := fun n => if (if n = d' then c else n) = q₂ then q₁ else if n = d' then c else n
  show Dull α _ ↔ Dull α (R.map (·.map g))
  constructor
  · intro h f hf
    rw [tints_map] at hf
    have gp : g c = g d' := by simp only [g, hp, if_false, if_true]
    have gq : g d = g c' := by
      simp only [g, ← h₁, ← h₂, if_true]; split <;> rfl
    let X : α := if u then f (g d) + f (g d) - f (g c) else f (g c)
    let Y : α := if u then f (g d) else f (g c) + f (g c) - f (g d)
    let f' : Nat → α := fun n => if n = b' then X else if n = a' then Y else f (g n)
    have ag : ∀ C ∈ R, f' C.a = f (g C.a) ∧ f' C.b = f (g C.b) ∧ f' C.c = f (g C.c) ∧
        f' C.d = f (g C.d) := by
      intro C hC
      obtain ⟨h1, h2, h3, h4⟩ := fx C hC
      obtain ⟨k1, k2, k3, k4⟩ := fy C hC
      simp only [f', h1, h2, h3, h4, k1, k2, k3, k4, if_false]
      exact ⟨trivial, trivial, trivial, trivial⟩
    have vx : f' b' = X := by simp only [f', if_true]
    have vy : f' a' = Y := by simp only [f', hyx, if_false, if_true]
    have vc : f' c = f (g c) := by simp only [f', hcx, hcy, if_false]
    have vd : f' d = f (g d) := by simp only [f', hdx, hdy, if_false]
    have vc' : f' c' = f (g d) := by simp only [f', hcx', hcy', if_false, gq]
    have vd' : f' d' = f (g c) := by simp only [f', hdx', hdy', if_false, gp]
    obtain ⟨v, hv⟩ := h f' (tints_cons.mpr ⟨by
        simp only [vx, vy, vc, vd, X, Y, Meets]; cases u <;> simp <;> grind,
      tints_cons.mpr ⟨by
        simp only [vx, vy, vc', vd', X, Y, Meets]; cases u <;> simp <;> grind,
        (tints_fresh ag).mpr hf⟩⟩)
    exact ⟨v, (even_map ..).mpr ((even_fresh ag).mp (even_cons.mp (even_cons.mp hv).2).2)⟩
  · intro h f hf
    obtain ⟨h1, h2⟩ := tints_cons.mp hf
    obtain ⟨h2, h3⟩ := tints_cons.mp h2
    have ep : f d' = f c := by cases u <;> simp [Meets] at h1 h2 <;> grind
    have eq : f c' = f d := by cases u <;> simp [Meets] at h1 h2 <;> grind
    have inner : ∀ v, f c = v → f d = v → f b' = v ∧ f a' = v := by
      intro v h4 h5; cases u <;> simp [Meets] at h1 h2 <;> constructor <;> grind
    have finish : ∀ v, f c = v → f d = v → Even f v R →
        ∃ v, Even f v (⟨b', a', c, d, u, w, o, o'⟩ :: ⟨a', b', c', d', !u, w', o₁, o₂⟩ :: R) := by
      intro v h4 h5 h6
      obtain ⟨h7, h8⟩ := inner v h4 h5
      exact ⟨v, even_cons.mpr ⟨⟨h7, h8, h4, h5⟩, even_cons.mpr ⟨⟨h8, h7, eq.trans h5, ep.trans h4⟩, h6⟩⟩⟩
    have two : ∀ n, (n = c ∨ n = d ∨ n = c' ∨ n = d') →
        ind c n + ind d n + ind c' n + ind d' n + occ n R = 2 := by
      intro n hn
      have k1 := hocc n; have k2 := heven n
      have z1 : ind b' n = 0 := by
        simp only [ind]; split
        · next e => subst e; rcases hn with e | e | e | e <;> simp_all
        · rfl
      have z2 : ind a' n = 0 := by
        simp only [ind]; split
        · next e => subst e; rcases hn with e | e | e | e <;> simp_all
        · rfl
      have m1 := nn c n; have m2 := nn d n; have m3 := nn c' n; have m4 := nn d' n
      have m5 := occ_nonneg n R
      rcases hn with e | e | e | e <;> have := ind_eq e.symm <;> omega
    have tc := two c (by simp); have td := two d (by simp)
    have tc' := two c' (by simp); have td' := two d' (by simp)
    by_cases hR : R = []
    · subst hR
      refine finish (f c) rfl ?_ (by simp [Even])
      have z : ∀ n, occ n [] = 0 := fun _ => rfl
      rw [z] at tc
      by_cases e1 : d = c
      · rw [e1]
      by_cases e2 : c' = c
      · rw [← eq, e2]
      · simp only [ind, e1, e2, hp.symm, if_false, if_true] at tc; omega
    · have hne : q₁ ≠ q₂ := fun e => hR (h12 e)
      have ag : ∀ C ∈ R, f (g C.a) = f C.a ∧ f (g C.b) = f C.b ∧ f (g C.c) = f C.c ∧
          f (g C.d) = f C.d := by
        have : ∀ n, f (g n) = f n := by
          have e1 : f q₁ = f d := by rw [h₁]; split
                                     · next e => rw [e, ep]
                                     · rfl
          have e2 : f q₂ = f d := by rw [h₂]; split
                                     · next e => rw [← ep, ← e, eq]
                                     · exact eq
          have e3 : ∀ n, f (if n = d' then c else n) = f n := by
            intro n; split
            · next e => rw [e, ep]
            · rfl
          intro n
          by_cases e : (if n = d' then c else n) = q₂
          · simp only [g, if_pos e]; rw [e1, ← e2, ← e, e3]
          · simp only [g, if_neg e]; exact e3 n
        exact fun C _ => ⟨this _, this _, this _, this _⟩
      obtain ⟨v, hv⟩ := h f ((tints_map ..).mpr ((tints_fresh ag).mpr h3))
      have hv := (even_fresh ag).mp ((even_map ..).mp hv)
      have val : ∀ n, 0 < occ n R → f n = v := fun n hn => value_of_occ hv hn
      have wc := val c; have wd := val d; have wc' := val c'; have wd' := val d'
      have goal : f c = v ∧ f d = v := by
        rw [h₁, h₂] at hne
        simp only [ind] at tc td tc' td'
        by_cases e1 : c = d <;> by_cases e2 : c = c' <;> by_cases e3 : d = c' <;>
          by_cases e4 : d = d' <;> by_cases e5 : c' = d' <;> grind
      exact finish v goal.1 goal.2 hv

/-- Values for the inner edges on one side of the triangle move give values on the other. -/
theorem swap_out {u₁ u₂ u₃ : Bool} (hm : Mixed u₁ u₂ u₃) {a a' b b' c c' X Y Z : α}
    (h1 : Meets u₁ c' b X Y) (h2 : Meets u₂ a' c Y Z) (h3 : Meets u₃ b' a Z X) :
    ∃ X Y Z, Meets u₁ X Y a a' ∧ Meets u₂ Y Z b b' ∧ Meets u₃ Z X c c' := by
  refine ⟨if u₁ then a' + a' - a else a, if u₁ then a' else a + a - a',
    if u₂ then b' else b + b - b', ?_⟩
  cases u₁ <;> cases u₂ <;> cases u₃ <;> simp [Mixed] at hm <;> simp [Meets] at h1 h2 h3 ⊢ <;>
    grind

theorem swap_in {u₁ u₂ u₃ : Bool} (hm : Mixed u₁ u₂ u₃) {a a' b b' c c' X Y Z : α}
    (h1 : Meets u₁ X Y a a') (h2 : Meets u₂ Y Z b b') (h3 : Meets u₃ Z X c c') :
    ∃ X Y Z, Meets u₁ c' b X Y ∧ Meets u₂ a' c Y Z ∧ Meets u₃ b' a Z X := by
  refine ⟨if u₁ then b + b - c' else c', if u₁ then b else c' + c' - b,
    if u₂ then c else a' + a' - c, ?_⟩
  cases u₁ <;> cases u₂ <;> cases u₃ <;> simp [Mixed] at hm <;> simp [Meets] at h1 h2 h3 ⊢ <;>
    grind

theorem meets_even {u : Bool} {a b c d v : α} (h : Meets u a b c d) :
    (a = v → b = v → c = v ∧ d = v) ∧ (c = v → d = v → a = v ∧ b = v) := by
  cases u <;> simp [Meets] at h <;> constructor <;> intro h1 h2 <;> constructor <;> grind

theorem dull_triangle {A B C : Coloured} {R : List Coloured} {x y z a a' b b' c c' : Nat}
    (hA : A.lab = (x, y, a, a')) (hB : B.lab = (y, z, b, b')) (hC : C.lab = (z, x, c, c'))
    (hocc : ∀ n, occ n (A :: B :: C :: R) ≤ 2) (hm : Mixed A.under B.under C.under) :
    Dull α (A :: B :: C :: R) ↔
      Dull α (A.passed c' b :: B.passed a' c :: C.passed b' a :: R) := by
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
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx hy hz
  -- change the values on the three inner edges
  let put (f : Nat → α) (X Y Z : α) : Nat → α := fun n =>
    if n = c2 then X else if n = b1 then Y else if n = c1 then Z else f n
  have pin : ∀ f X Y Z, put f X Y Z c2 = X ∧ put f X Y Z b1 = Y ∧ put f X Y Z c1 = Z := by
    intro f X Y Z; simp [put, n12.symm, n23.symm, n13.symm]
  have pout : ∀ f X Y Z, put f X Y Z a3 = f a3 ∧ put f X Y Z a4 = f a4 ∧ put f X Y Z b3 = f b3 ∧
      put f X Y Z b4 = f b4 ∧ put f X Y Z c3 = f c3 ∧ put f X Y Z c4 = f c4 := by
    intro f X Y Z; simp [put, hx.2, hy.2, hz.2]
  have ag : ∀ f X Y Z, ∀ C ∈ R, put f X Y Z C.a = f C.a ∧ put f X Y Z C.b = f C.b ∧
      put f X Y Z C.c = f C.c ∧ put f X Y Z C.d = f C.d := by
    intro f X Y Z C hC
    obtain ⟨h1, h2, h3, h4⟩ := fx C hC
    obtain ⟨k1, k2, k3, k4⟩ := fy C hC
    obtain ⟨l1, l2, l3, l4⟩ := fz C hC
    simp [put, h1, h2, h3, h4, k1, k2, k3, k4, l1, l2, l3, l4]
  constructor
  · intro h f hf
    simp only [tints_cons, Coloured.passed] at hf
    obtain ⟨h1, h2, h3, h4⟩ := hf
    obtain ⟨X, Y, Z, l1, l2, l3⟩ := swap_out hm h1 h2 h3
    obtain ⟨p1, p2, p3⟩ := pin f X Y Z
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := pout f X Y Z
    obtain ⟨v, hv⟩ := h (put f X Y Z) (by
      simp only [tints_cons, p1, p2, p3, q1, q2, q3, q4, q5, q6]
      exact ⟨l1, l2, l3, (tints_fresh (ag f X Y Z)).mpr h4⟩)
    simp only [even_cons, p1, p2, p3, q1, q2, q3, q4, q5, q6] at hv
    obtain ⟨⟨_, _, k3, k4⟩, ⟨_, _, k5, k6⟩, ⟨_, _, k7, k8⟩, k9⟩ := hv
    have m1 := (meets_even h1).1 k8 k5
    have m2 := (meets_even h2).1 k4 k7
    exact ⟨v, even_cons.mpr ⟨⟨k8, k5, m1.1, m1.2⟩, even_cons.mpr ⟨⟨k4, k7, m2.1, m2.2⟩,
      even_cons.mpr ⟨⟨k6, k3, m2.2, m1.1⟩, (even_fresh (ag f X Y Z)).mp k9⟩⟩⟩⟩
  · intro h f hf
    simp only [tints_cons] at hf
    obtain ⟨h1, h2, h3, h4⟩ := hf
    obtain ⟨X, Y, Z, l1, l2, l3⟩ := swap_in hm h1 h2 h3
    obtain ⟨p1, p2, p3⟩ := pin f X Y Z
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := pout f X Y Z
    obtain ⟨v, hv⟩ := h (put f X Y Z) (by
      simp only [tints_cons, Coloured.passed, p1, p2, p3, q1, q2, q3, q4, q5, q6]
      exact ⟨l1, l2, l3, (tints_fresh (ag f X Y Z)).mpr h4⟩)
    simp only [even_cons, Coloured.passed, p1, p2, p3, q1, q2, q3, q4, q5, q6] at hv
    obtain ⟨⟨k1, k2, _, _⟩, ⟨k3, k4, _, _⟩, ⟨k5, k6, _, _⟩, k9⟩ := hv
    have m1 := (meets_even h1).2 k6 k3
    have m2 := (meets_even h2).2 k2 k5
    exact ⟨v, even_cons.mpr ⟨⟨m1.1, m1.2, k6, k3⟩, even_cons.mpr ⟨⟨m1.2, m2.2, k2, k5⟩,
      even_cons.mpr ⟨⟨m2.2, m1.1, k4, k1⟩, (even_fresh (ag f X Y Z)).mp k9⟩⟩⟩⟩

/-! ## Plain diagrams -/

/-- The same property for a plain diagram. -/
def Dullness (α : Type) [Lean.Grind.CommRing α] (d : Diagram) : Prop :=
  ∀ A, Plain A d → Dull α A

theorem plain_tints {A B : List Coloured} {d : Diagram} (hA : Plain A d) (hB : Plain B d)
    (h : Dull α A) : Dull α B := by
  have tr : ∀ {A B : List Coloured}, Plain A d → Plain B d → ∀ D ∈ B, ∃ C ∈ A,
      C.lab = D.lab ∧ C.under = D.under := by
    intro A B hA hB D hD
    have : D.lab ∈ d := by rw [← hB.1]; exact List.mem_map_of_mem hD
    rw [← hA.1] at this
    obtain ⟨C, hC, e⟩ := List.mem_map.mp this
    exact ⟨C, hC, e, by rw [hA.2 C hC, hB.2 D hD]⟩
  intro f hf
  obtain ⟨v, hv⟩ := h f (fun C hC => by
    obtain ⟨D, hD, e, eu⟩ := tr hB hA C hC
    have := hf D hD
    obtain ⟨e1, e2, e3, e4⟩ := lab_eq (C := D) (x := C.a) (y := C.b) (p := C.c) (q := C.d) e
    rwa [e1, e2, e3, e4, eu] at this)
  refine ⟨v, fun D hD => ?_⟩
  obtain ⟨C, hC, e, _⟩ := tr hA hB D hD
  have := hv C hC
  obtain ⟨e1, e2, e3, e4⟩ := lab_eq (C := C) (x := D.a) (y := D.b) (p := D.c) (q := D.d) e
  rwa [e1, e2, e3, e4] at this

theorem dullness_iff {A : List Coloured} {d : Diagram} (hA : Plain A d) :
    Dullness α d ↔ Dull α A := ⟨fun h => h A hA, fun h _ hB => plain_tints hA hB h⟩

theorem join_eq {p q : Nat} {d e : Diagram} (h : join p q d = some e) (hpq : p = q) : d = [] := by
  simp only [join, hpq, beq_self_eq_true, if_true] at h
  split at h
  · next hd => simpa using hd
  · simp at h

theorem plain_nil {A : List Coloured} (h : Plain A []) : A = [] := by have := h.1; simpa using this

theorem dullness_move {d e : Diagram} {m : Move} {L : Layout} (hL : L.fits d = true)
    (h : applyMove d m = some e) : Dullness α d ↔ Dullness α e := by
  have hP := fits_spec hL
  generalize paint d L.bits = P at hP
  rw [dullness_iff hP.plain]
  cases m with
  | r1 i r =>
    obtain ⟨c, x, p, q, hc, hr, hj⟩ := inv_r1 h
    obtain ⟨C, hC, hl, _⟩ := plain_get hP.plain hc
    have same : Same P (turns r C :: P.eraseIdx i) :=
      .trans (.perm (perm_eraseIdx P i C hC)) (same_turns r C _)
    have hR := erase_plain hP.plain i
    have ho : ∀ n, occ n (turns r C :: P.eraseIdx i) = occ n P := fun n => by
      rw [occ_turns, ← occ_perm (perm_eraseIdx P i C hC)]
    rw [same.dull, dull_kink (by rw [turns_lab, hl, hr]) (fun n => ho n ▸ hP.twice n)
      (fun n => ends_even (same.coherent.mp hP.coherent) n)
      (fun e => plain_nil (join_eq hj e ▸ hR)), dullness_iff (join_plain hR hj)]
  | r2 i r j s =>
    obtain ⟨c, c', x, y, p, q, p', q', hc, hc', hr, hs, hij, hpar, hj, hp⟩ := inv_r2 h
    obtain ⟨R, A, B, same, hA, hB, hu, hocc, hR⟩ := bigon_parts hP hc hc' hr hs hij hpar
    have hR' := map_plain hR fun n => if n = p' then p else n
    have hj' := join_plain (d := rename p' p ((d.eraseIdx (max i j)).eraseIdx (min i j)))
      (by simpa only [rename, beq_iff_eq] using hR') hj
    rw [same.dull, dull_bigon hA hB hu hocc (fun n => ends_even (same.coherent.mp hP.coherent) n)
      hp rfl rfl (fun e => by
        have h0 := join_eq hj e
        have : (d.eraseIdx (max i j)).eraseIdx (min i j) = [] := by simpa [rename] using h0
        exact plain_nil (this ▸ hR)), dullness_iff hj', List.map_map]
    rfl
  | r3 i r j s k t =>
    obtain ⟨Q, R, A, B, C, x, y, z, a, a', b, b', c, c', same, sameQ, hQ, lA, lB, lC, hocc, hm⟩ :=
      triangle_parts hP h
    rw [same.dull, dull_triangle lA lB lC hocc hm, dullness_iff hQ, sameQ.dull]

theorem dullness_sees {d e : Diagram} (h : ∀ A, Plain A d → ∃ B, Same A B ∧ Plain B e)
    (he : Dullness α e) : Dullness α d := fun A hA =>
  let ⟨B, h1, h2⟩ := h A hA
  h1.dull.mpr (he B h2)

theorem dullness_map {d : Diagram} {k g : Nat → Nat} (h : ∀ n ∈ labels d, g (k n) = n)
    (hd : Dullness α (mapLabels k d)) : Dullness α d := by
  intro A hA f hf
  have ag : ∀ C ∈ A, f (g (k C.a)) = f C.a ∧ f (g (k C.b)) = f C.b ∧ f (g (k C.c)) = f C.c ∧
      f (g (k C.d)) = f C.d := by
    intro C hC
    obtain ⟨h1, h2, h3, h4⟩ := mem_labels hA hC
    rw [h _ h1, h _ h2, h _ h3, h _ h4]; exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨v, hv⟩ := hd _ (map_plain hA k) (fun n => f (g n))
    ((tints_map ..).mpr ((tints_fresh ag).mpr hf))
  exact ⟨v, (even_fresh ag).mp ((even_map ..).mp hv)⟩

theorem dullness_relabel {d e : Diagram} {w : List (Nat × Nat)} (h : sameDiagram d e w = true) :
    Dullness α d ↔ Dullness α e := by
  obtain ⟨f, k, g, p1, hhalf, hk, hg, h1, h2⟩ := relabel_parts h
  have half := half_turn_list f (w := w) hhalf
  constructor
  · intro hd
    refine dullness_map h2 ?_
    rw [← hg]
    refine dullness_sees half.2 (dullness_sees (fun A hA => ?_) hd)
    obtain ⟨B, h1, h2⟩ := lift_perm (A := A) p1 hA
    exact ⟨B, .perm h1, h2⟩
  · intro he
    refine dullness_sees (fun A hA => ?_) (dullness_sees half.1 (dullness_map h1 (hk ▸ he)))
    obtain ⟨B, h1, h2⟩ := lift_perm (A := A) p1.symm hA
    exact ⟨B, .perm h1, h2⟩

theorem dullness_equivalent {d e : Diagram} (h : Equivalent d e) :
    Dullness α d ↔ Dullness α e := by
  induction h with
  | refl => exact .rfl
  | move m L L' path hd he hk h => exact dullness_move hd h
  | relabel w h => exact dullness_relabel h
  | symm _ ih => exact ih.symm
  | trans _ _ h1 h2 => exact h1.trans h2

theorem dull_of_unknots {d : Diagram} {n : Nat} (h : Unknots d n) : n = 0 → Dullness α d := by
  induction h with
  | round n =>
    intro _ A hA f _
    rw [plain_nil hA]; exact ⟨f 0, by simp [Even]⟩
  | equivalent he _ ih => exact fun h0 => (dullness_equivalent he).mpr (ih h0)
  | change i _ _ => exact fun h0 => absurd h0 (by omega)

/-- `v` gives a value mod `p` to each edge. It is a colouring, and not constant. -/
def tinted (p : Nat) [NeZero p] (d : Diagram) (v : List Nat) : Bool :=
  let f : Nat → Fin p := fun n => Fin.ofNat p (v.getD n 0)
  d.all (fun (a, b, c, e) => f b == f e && f a + f c == f b + f b) &&
  d.any (fun (a, b, _, _) => f a != f b)

/-- **A diagram with a colouring that is not constant is knotted.** -/
theorem needs_of_tinted (p : Nat) [NeZero p] {d : Diagram} {v : List Nat}
    (h : tinted p d v = true) {n : Nat} (hn : Unknots d n) : 1 ≤ n := by
  simp only [tinted, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    bne_iff_ne] at h
  obtain ⟨h1, c, hc, h2⟩ := h
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exfalso
    let A : List Coloured := d.map fun (a, b, c, e) => ⟨a, b, c, e, true, true, true, true⟩
    have hA : Plain A d := by
      constructor
      · simp only [A, List.map_map]; exact List.map_id d
      · intro C hC; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hC; rfl
    obtain ⟨v, hv⟩ := dull_of_unknots (α := Fin p) hn h0 A hA
      (fun n => Fin.ofNat p (v.getD n 0)) (fun C hC => by
      obtain ⟨⟨a, b, c, e⟩, hc, rfl⟩ := List.mem_map.mp hC
      simpa only [Meets, if_true] using h1 _ hc)
    have := hv _ (List.mem_map_of_mem hc)
    exact h2 (this.1.trans this.2.1.symm)
  · exact h0

end KnotCert
