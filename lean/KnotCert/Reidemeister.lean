import KnotCert.Coloured

/-!
# Each Reidemeister move keeps the signature

A kink adds a square to the form or nothing. A two-sided face adds a hyperbolic
plane or nothing. For the triangle, the white star and the black triangle differ
by completing one square. The correction term accounts for the squares.
-/

namespace KnotCert

def put (x : Vec) (n : Nat) (r : Rat) : Vec := fun m => if m = n then r else x m
def unit (n : Nat) : Vec := put (fun _ => 0) n 1

/-- The label `n` is not used in `R`. -/
def Fresh (R : List Coloured) (n : Nat) : Prop := ∀ C ∈ R, C.Avoids n

theorem agree_put {R : List Coloured} {n : Nat} (h : Fresh R n) (x : Vec) (r : Rat) :
    Agree R (put x n r) x := by
  intro C hC
  have := h C hC
  simp only [Coloured.Avoids] at this
  simp [put, this]

theorem agree_trans {R : List Coloured} {x y z : Vec} (h : Agree R x y) (h' : Agree R y z) :
    Agree R x z := fun C hC => by
  have := h C hC; have := h' C hC; simp_all

theorem agree_refl (R : List Coloured) (x : Vec) : Agree R x x := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> rfl
theorem sg_inj {a b : Bool} (h : sg a = sg b) : a = b := by cases a <;> cases b <;> simp_all [sg]
theorem sg_neg {a b : Bool} (h : sg a = -sg b) : a = !b := by
  cases a <;> cases b <;> simp_all [sg]

theorem total_at {R : List Coloured} {n : Nat} (h : Fresh R n) :
    total (·.sides (at_ n)) R = 0 ∧ total (·.flow (at_ n)) R = 0 := by
  induction R with
  | nil => simp [total]
  | cons C R ih =>
    have h1 := h C (by simp)
    have := ih fun D hD => h D (by simp [hD])
    simp only [Coloured.Avoids] at h1
    simp only [total, this.1, this.2]
    simp [Coloured.sides, Coloured.flow, at_, h1]

/-- The two sums over `R`, kept folded. -/
def sidesOf (R : List Coloured) (g : Nat → Int) : Int := total (·.sides g) R
def flowOf (R : List Coloured) (g : Nat → Int) : Int := total (·.flow g) R

def corrOf (R : List Coloured) : Int := total (·.corr) R

theorem corr_cons (C R) : corrOf (C :: R) = C.corr + corrOf R := rfl
theorem corr_map (f : Nat → Nat) (R) : corrOf (R.map (·.map f)) = corrOf R :=
  (total_map f (fun _ => 0) R).2.2

theorem signature_of_exceeds {A B : List Coloured} {a b : Nat}
    (h : Exceeds (Space A) (form A) (Space B) (form B) a b)
    (hc : corrOf A = corrOf B + a - b) {s : Int} :
    Signature A s ↔ Signature B s := by
  have := h.hasSig (s := s + total (·.corr) A)
  rw [Signature, this, Signature]
  have e : s + total (·.corr) A - a + b = s + total (·.corr) B := by
    simp only [corrOf] at hc; omega
  rw [e]

theorem Coherent.head {C : Coloured} {R : List Coloured} (h : Coherent (C :: R)) (g : Nat → Int) :
    C.sides g + sidesOf R g = 0 ∧ C.flow g + flowOf R g = 0 := h g

theorem sides_at {R : List Coloured} {n : Nat} (h : Fresh R n) : sidesOf R (at_ n) = 0 :=
  (total_at h).1
theorem flow_at {R : List Coloured} {n : Nat} (h : Fresh R n) : flowOf R (at_ n) = 0 :=
  (total_at h).2

theorem coherent_map {R : List Coloured} {f : Nat → Nat}
    (h : ∀ g : Nat → Int, sidesOf R (fun n => g (f n)) = 0 ∧ flowOf R (fun n => g (f n)) = 0) :
    Coherent (R.map (·.map f)) := fun g => by
  rw [(total_map f g R).1, (total_map f g R).2.1]; exact h g

/-! ## The kink -/

theorem kink {C : Coloured} {R : List Coloured} {x p q : Nat} {f : Nat → Nat}
    (ha : C.a = x) (hb : C.b = x) (hc : C.c = p) (hd : C.d = q)
    (hx : Fresh R x) (hp : p ≠ x) (hq : q ≠ x)
    (hf : ∀ n, n ≠ q → f n = n) (hfq : f q = p) (h : Coherent (C :: R)) :
    Coherent (R.map (·.map f)) ∧
    ∀ s, Signature (C :: R) s ↔ Signature (R.map (·.map f)) s := by
  have hfp : f p = p := by
    by_cases e : p = q
    · rw [e, hfq, e]
    · exact hf p e
  have hop : C.bd = !C.ac := by
    have := (h.head (at_ x)).2
    simp only [flow_at hx, Coloured.flow, ha, hb, hc, hd, at_, hp, hq] at this
    apply sg_neg; simp at this; omega
  constructor
  · refine coherent_map fun g => ?_
    have := h.head fun n => g (f n)
    simp only [Coloured.sides, Coloured.flow, ha, hb, hc, hd, hfp, hfq, hop, sg_not] at this
    constructor <;> grind
  · intro s
    have back : ∀ y : Vec, y p = y q → (fun n => y (f n)) = y := by
      intro y hy; funext n
      by_cases e : n = q
      · subst e; simp [hfq, hy]
      · simp [hf n e]
    have hF : ∀ y, Space (C :: R) y → y p = y q ∧ (C.white = false → y x = y p) := by
      intro y hy
      have := (space_cons.mp hy).1
      simp only [Coloured.Flat, ha, hb, hc, hd] at this
      split at this <;> simp_all
    have down : ∀ y, Space (C :: R) y → Space (R.map (·.map f)) y ∧
        goeritz (R.map (·.map f)) y y = goeritz R y y := by
      intro y hy
      rw [space_map, goeritz_map, back y (hF y hy).1]
      exact ⟨(space_cons.mp hy).2, rfl⟩
    let g : Vec → Vec := fun y => put (fun n => y (f n)) x (y p)
    have hg : Linear g := by
      intro y r z; funext n; simp only [g, put, axpy]; split <;> rfl
    have ag : ∀ y, Agree R (g y) (fun n => y (f n)) := fun y => agree_put hx _ _
    have gx : ∀ y, g y x = y p := fun y => by simp [g, put]
    have gp : ∀ y, g y p = y p := fun y => by simp [g, put, hp, hfp]
    have gq : ∀ y, g y q = y p := fun y => by simp [g, put, hq, hfq]
    have up : ∀ y, Space (R.map (·.map f)) y → Space (C :: R) (g y) ∧
        goeritz R (g y) (g y) = goeritz (R.map (·.map f)) y y := by
      intro y hy
      rw [space_map] at hy
      refine ⟨space_cons.mpr ⟨?_, (space_agree (ag y)).mpr hy⟩, ?_⟩
      · simp [Coloured.Flat, ha, hb, hc, hd, gx, gp, gq]
      · rw [goeritz_map, goeritz_agree (ag y) (ag y)]
    cases hw : C.white with
    | false =>
      refine signature_of_exceeds (a := 0) (b := 0) (exceeds_same (space_closed _) (space_closed _)
        Linear.id hg ?_ ?_) ?_
      · intro y hy
        refine ⟨(down y hy).1, ?_⟩
        have := (hF y hy).2 hw
        simp only [form, goeritz, Coloured.term, ha, hc, (down y hy).2, this]; grind
      · intro y hy
        refine ⟨(up y hy).1, ?_⟩
        simp only [form, goeritz, Coloured.term, ha, hc, (up y hy).2, gx, gp]; grind
      · simp only [corr_cons, corr_map, Coloured.corr, hop, hw]
        cases C.ac <;> simp
    | true =>
      have hu : Agree R (unit x) (fun _ => 0) := agree_put hx _ _
      have ux : unit x x = 1 := by simp [unit, put]
      have up' : unit x p = 0 := by simp [unit, put, hp]
      have uq : unit x q = 0 := by simp [unit, put, hq]
      have hz : Space (C :: R) (unit x) := space_cons.mpr
        ⟨by simp [Coloured.Flat, ha, hb, hc, hd, hw, ux, up', uq],
          (space_agree hu).mpr (space_zero R)⟩
      have hl : Functional fun y => y x - y p := by intro y r z; simp only [axpy]; grind
      have hcorr : corrOf (C :: R) = C.sign + corrOf (R.map (·.map f)) := by
        simp only [corr_cons, corr_map, Coloured.corr, hop, hw]
        cases C.ac <;> simp
      cases hu' : C.under with
      | true =>
        have hs : C.sign = 1 := by simp [Coloured.sign, hw, hu']
        refine signature_of_exceeds (a := 1) (b := 0) (split_square (l := fun y => y x - y p)
          (z := unit x) (space_closed _) (space_closed _) Linear.id hg hl ?_ ?_ hz ?_) ?_
        · intro y hy
          refine ⟨(down y hy).1, ?_⟩
          simp only [form, goeritz, Coloured.term, ha, hc, (down y hy).2, hs]; grind
        · intro y hy
          refine ⟨(up y hy).1, ?_, ?_⟩
          · simp only [form, goeritz, Coloured.term, ha, hc, (up y hy).2, gx, gp]; grind
          · simp only [form, goeritz, Coloured.term, ha, hc, gx, gp,
              goeritz_agree (agree_refl R _) hu, goeritz_zero']; grind
        · simp only [form, goeritz, Coloured.term, ha, hc, ux, up', hs,
            goeritz_agree hu hu, goeritz_zero]; decide +kernel
        · omega
      | false =>
        have hs : C.sign = -1 := by simp [Coloured.sign, hw, hu']
        refine signature_of_exceeds (a := 0) (b := 1) (Exceeds.flip (split_square
          (l := fun y => y x - y p) (z := unit x) (space_closed _) (space_closed _)
          Linear.id hg hl ?_ ?_ hz ?_)) ?_
        · intro y hy
          refine ⟨(down y hy).1, ?_⟩
          simp only [Form.neg, form, goeritz, Coloured.term, ha, hc, (down y hy).2, hs]; grind
        · intro y hy
          refine ⟨(up y hy).1, ?_, ?_⟩
          · simp only [Form.neg, form, goeritz, Coloured.term, ha, hc, (up y hy).2, gx, gp]; grind
          · simp only [Form.neg, form, goeritz, Coloured.term, ha, hc, gx, gp,
              goeritz_agree (agree_refl R _) hu, goeritz_zero']; grind
        · simp only [Form.neg, form, goeritz, Coloured.term, ha, hc, ux, up', hs,
            goeritz_agree hu hu, goeritz_zero]; decide +kernel
        · omega

/-! ## The two-sided face -/

/-- `hface` is only needed when the two-sided face is white. It says that `p` and
`q` still border a common white face once the two crossings are gone. -/
theorem bigon {R : List Coloured} {x y p q p' q' : Nat} {u w o r w' o' r' : Bool} {f : Nat → Nat}
    (hx : Fresh R x) (hy : Fresh R y) (hxy : x ≠ y)
    (hpx : p ≠ x ∧ p ≠ y) (hqx : q ≠ x ∧ q ≠ y) (hpx' : p' ≠ x ∧ p' ≠ y) (hqx' : q' ≠ x ∧ q' ≠ y)
    (hfp : f p' = f p) (hfq : f q' = f q)
    (hback : ∀ (v : Vec), v p = v p' → v q = v q' → ∀ n, v (f n) = v n)
    (hface : w = true → ∀ v, Space R v → v p = v q)
    (h : Coherent (⟨x, y, p, q, u, w, o, r⟩ :: ⟨y, x, q', p', !u, w', o', r'⟩ :: R)) :
    Coherent (R.map (·.map f)) ∧ ∀ s,
      Signature (⟨x, y, p, q, u, w, o, r⟩ :: ⟨y, x, q', p', !u, w', o', r'⟩ :: R) s ↔
      Signature (R.map (·.map f)) s := by
  have hyx := hxy.symm
  have key : ∀ g : Nat → Int,
      sg w * (g x - g y + g p - g q) + (sg w' * (g y - g x + g q' - g p') + sidesOf R g) = 0 ∧
      sg o * (g x - g p) + sg r * (g y - g q) +
        (sg o' * (g y - g q') + sg r' * (g x - g p') + flowOf R g) = 0 := fun g => h g
  have hw : w' = w := by
    have := (key (at_ x)).1
    simp only [sides_at hx, at_, hpx, hqx, hpx', hqx', hyx] at this
    apply sg_inj; simp at this; omega
  have hr : r' = !o := by
    have := (key (at_ x)).2
    simp only [flow_at hx, at_, hpx, hqx, hpx', hqx', hyx] at this
    apply sg_neg; simp at this; omega
  have ho : o' = !r := by
    have := (key (at_ y)).2
    simp only [flow_at hy, at_, hpx, hqx, hpx', hqx', hxy] at this
    apply sg_neg; simp at this; omega
  subst hw hr ho
  constructor
  · refine coherent_map fun g => ?_
    have := key fun n => g (f n)
    simp only [hfp, hfq, sg_not] at this
    constructor <;> grind
  · intro s
    have down : ∀ v : Vec, v p = v p' → v q = v q' →
        (Space (R.map (·.map f)) v ↔ Space R v) ∧
        goeritz (R.map (·.map f)) v v = goeritz R v v := by
      intro v h1 h2
      have : (fun n => v (f n)) = v := funext (hback v h1 h2)
      rw [space_map, goeritz_map, this]; exact ⟨Iff.rfl, rfl⟩
    have hcorr : corrOf (⟨x, y, p, q, u, w', o, r⟩ :: ⟨y, x, q', p', !u, w', !r, !o⟩ :: R) =
        corrOf (R.map (·.map f)) := by
      simp only [corr_cons, corr_map, Coloured.corr, Coloured.sign]
      cases u <;> cases w' <;> cases o <;> cases r <;> simp <;> omega
    let g : Vec → Vec := fun v => put (put (fun n => v (f n)) x (v (f q))) y (v (f p))
    have hg : Linear g := by
      intro v t z; funext n; simp only [g, put, axpy]; split
      · rfl
      · split <;> rfl
    have ag : ∀ v, Agree R (g v) (fun n => v (f n)) := fun v =>
      agree_trans (agree_put hy _ _) (agree_put hx _ _)
    have gx : ∀ v, g v x = v (f q) := fun v => by simp [g, put, hxy]
    have gy : ∀ v, g v y = v (f p) := fun v => by simp [g, put]
    have gp : ∀ v, g v p = v (f p) := fun v => by simp [g, put, hpx]
    have gq : ∀ v, g v q = v (f q) := fun v => by simp [g, put, hqx]
    have gp' : ∀ v, g v p' = v (f p) := fun v => by simp [g, put, hpx', hfp]
    have gq' : ∀ v, g v q' = v (f q) := fun v => by simp [g, put, hqx', hfq]
    have upR : ∀ v, Space (R.map (·.map f)) v → Space R (g v) ∧
        goeritz R (g v) (g v) = goeritz (R.map (·.map f)) v v := by
      intro v hv
      rw [space_map] at hv
      exact ⟨(space_agree (ag v)).mpr hv, by rw [goeritz_map, goeritz_agree (ag v) (ag v)]⟩
    cases w' with
    | false =>
      refine signature_of_exceeds (a := 0) (b := 0) (exceeds_same (space_closed _) (space_closed _)
        Linear.id hg ?_ ?_) (by omega)
      · intro v hv
        rw [space_cons, space_cons] at hv
        simp only [Coloured.Flat, Bool.false_eq_true, if_false] at hv
        have d := down v (by grind) (by grind)
        refine ⟨d.1.mpr hv.2.2, ?_⟩
        simp only [form, goeritz, Coloured.term, Coloured.sign, d.2]
        cases u <;> simp <;> grind
      · intro v hv
        refine ⟨?_, ?_⟩
        · rw [space_cons, space_cons]
          simp only [Coloured.Flat, Bool.false_eq_true, if_false, gx, gy, gp, gq, gp', gq']
          exact ⟨⟨by trivial, by trivial⟩, ⟨by trivial, by trivial⟩, (upR v hv).1⟩
        · simp only [form, goeritz, Coloured.term, Coloured.sign, (upR v hv).2, gx, gy, gp, gq']
          cases u <;> simp <;> grind
    | true =>
      let z : Vec := put (unit x) y 1
      have hz : Agree R z (fun _ => 0) := agree_trans (agree_put hy _ _) (agree_put hx _ _)
      have zx : z x = 1 := by simp [z, unit, put]
      have zy : z y = 1 := by simp [z, put]
      have zp : z p = 0 := by simp [z, unit, put, hpx]
      have zq : z q = 0 := by simp [z, unit, put, hqx]
      have zp' : z p' = 0 := by simp [z, unit, put, hpx']
      have zq' : z q' = 0 := by simp [z, unit, put, hqx']
      have same : ∀ v, Space (R.map (·.map f)) v → v (f p) = v (f q) := by
        intro v hv
        have := hface rfl _ ((space_agree (ag v)).mpr ((space_map f R v).mp hv))
        rwa [gp, gq] at this
      obtain ⟨a, ha⟩ := split_plane
        (V := Space (⟨x, y, p, q, u, true, o, r⟩ :: ⟨y, x, q', p', !u, true, !r, !o⟩ :: R))
        (F := form (⟨x, y, p, q, u, true, o, r⟩ :: ⟨y, x, q', p', !u, true, !r, !o⟩ :: R))
        (V' := Space (R.map (·.map f))) (F' := form (R.map (·.map f)))
        (g := g) (u := fun v => v p' - v p) (z := z) (c := if u then 1 else -1)
        (space_closed _) (space_closed _) hg
        (by intro v t v'; simp only [axpy]; grind) (by cases u <;> decide +kernel)
        (by
          intro v hv h0
          rw [space_cons, space_cons] at hv
          simp only [Coloured.Flat, if_true] at hv
          have d := down v (by grind) (by grind)
          refine ⟨d.1.mpr hv.2.2, ?_⟩
          simp only [form, goeritz, Coloured.term, Coloured.sign, d.2]
          cases u <;> simp <;> grind)
        (by
          intro v hv
          have e := same v hv
          refine ⟨?_, ?_, by simp only [gp, gp']; grind⟩
          · rw [space_cons, space_cons]
            simp only [Coloured.Flat, if_true, gx, gy, gp, gq, gp', gq', e]
            exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, (upR v hv).1⟩
          · simp only [form, goeritz, Coloured.term, Coloured.sign, (upR v hv).2, gx, gy, gp, gq', e]
            cases u <;> simp <;> grind)
        (by
          rw [space_cons, space_cons]
          simp only [Coloured.Flat, if_true, zx, zy, zp, zq, zp', zq']
          exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, (space_agree hz).mpr (space_zero R)⟩)
        (by
          simp only [form, goeritz, Coloured.term, Coloured.sign, zx, zy, zp, zq',
            goeritz_agree hz hz, goeritz_zero]
          cases u <;> simp <;> grind)
        (by
          intro v hv
          rw [space_cons, space_cons] at hv
          simp only [Coloured.Flat, if_true] at hv
          simp only [form, goeritz, Coloured.term, Coloured.sign, zx, zy, zp, zq',
            goeritz_agree (agree_refl R _) hz, goeritz_zero']
          cases u <;> simp <;> grind)
      exact signature_of_exceeds ha (by omega)

end KnotCert
