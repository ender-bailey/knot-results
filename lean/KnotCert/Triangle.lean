import KnotCert.Reidemeister

/-! # The triangle move keeps the signature -/

namespace KnotCert

/-- The three crossings of a triangular face with edges `x`, `y`, `z`. -/
def star (x y z a a' b b' c c' : Nat) (u₁ u₂ u₃ w o p r : Bool) (R : List Coloured) :
    List Coloured :=
  ⟨x, y, a, a', u₁, w, o, p⟩ :: ⟨y, z, b, b', u₂, w, !p, r⟩ ::
    ⟨z, x, c, c', u₃, w, !r, !o⟩ :: R

/-- The same strands after the move. The small face has the other colour. -/
def delta (x y z a a' b b' c c' : Nat) (u₁ u₂ u₃ w o p r : Bool) (R : List Coloured) :
    List Coloured :=
  ⟨c', b, x, y, u₁, !w, o, p⟩ :: ⟨a', c, y, z, u₂, !w, !p, r⟩ ::
    ⟨b', a, z, x, u₃, !w, !r, !o⟩ :: R

variable {R : List Coloured} {x y z a a' b b' c c' : Nat} {u₁ u₂ u₃ w o p r : Bool}

theorem triangle_coherent (h : Coherent (star x y z a a' b b' c c' u₁ u₂ u₃ w o p r R)) :
    Coherent (delta x y z a a' b b' c c' u₁ u₂ u₃ w o p r R) := by
  intro g
  have h1 := h.head g
  have h2 : sidesOf (star x y z a a' b b' c c' u₁ u₂ u₃ w o p r R) g = 0 ∧
    flowOf (star x y z a a' b b' c c' u₁ u₂ u₃ w o p r R) g = 0 := h g
  show sidesOf (delta x y z a a' b b' c c' u₁ u₂ u₃ w o p r R) g = 0 ∧
    flowOf (delta x y z a a' b b' c c' u₁ u₂ u₃ w o p r R) g = 0
  have e1 : ∀ C S, sidesOf (C :: S) g = C.sides g + sidesOf S g := fun _ _ => rfl
  have e2 : ∀ C S, flowOf (C :: S) g = C.flow g + flowOf S g := fun _ _ => rfl
  clear h1
  simp only [star, delta, e1, e2, Coloured.sides, Coloured.flow, sg_not] at *
  constructor
  · have := h2.1; grind
  · have := h2.2; grind

/-- What the three signs have in common: they are not all equal. -/
def Mixed (u₁ u₂ u₃ : Bool) : Prop := ¬(u₁ = u₂ ∧ u₂ = u₃)

def pm (b : Bool) : Rat := if b then 1 else -1

theorem triangle_white (hx : Fresh R x) (hy : Fresh R y) (hz : Fresh R z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hout : ∀ n ∈ [a, a', b, b', c, c'], n ≠ x ∧ n ≠ y ∧ n ≠ z) (hu : Mixed u₁ u₂ u₃) (s : Int) :
    Signature (star x y z a a' b b' c c' u₁ u₂ u₃ true o p r R) s ↔
    Signature (delta x y z a a' b b' c c' u₁ u₂ u₃ true o p r R) s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hout
  obtain ⟨ha, ha', hb, hb', hc, hc'⟩ := hout
  have hyx := hxy.symm; have hzy := hyz.symm; have hzx := hxz.symm
  -- `e` is the sum of the three signs, and `m` the point where the square is centred
  let e : Rat := pm u₁ + pm u₂ + pm u₃
  let m : Vec → Rat := fun v => e * (pm u₁ * v a + pm u₂ * v b + pm u₃ * v c)
  let l : Vec → Rat := fun v => v x - m v
  let P : Vec → Rat → Rat → Rat → Vec := fun v i j k => put (put (put v x i) y j) z k
  have Px : ∀ v i j k, P v i j k x = i := fun v i j k => by simp [P, put, hxy, hxz]
  have Py : ∀ v i j k, P v i j k y = j := fun v i j k => by simp [P, put, hyz]
  have Pz : ∀ v i j k, P v i j k z = k := fun v i j k => by simp [P, put]
  have Pn : ∀ n, n ≠ x ∧ n ≠ y ∧ n ≠ z → ∀ v i j k, P v i j k n = v n :=
    fun n hn v i j k => by simp [P, put, hn]
  have PR : ∀ v i j k, Agree R (P v i j k) v := fun v i j k =>
    agree_trans (agree_put hz _ _) (agree_trans (agree_put hy _ _) (agree_put hx _ _))
  let f : Vec → Vec := fun v => P v (v b) (v c) (v a)
  let g : Vec → Vec := fun v => P v (m v) (m v) (m v)
  let t : Vec := P (fun _ => 0) 1 1 1
  have hm : Functional m := by intro v i v'; simp only [m, axpy]; grind
  have hl : Functional l := by intro v i v'; simp only [l, hm v i v', axpy]; grind
  have hf : Linear f := by
    intro v i v'; funext n; simp only [f, P, put, axpy]
    repeat' split
    all_goals rfl
  have hg : Linear g := by
    intro v i v'; funext n; simp only [g, P, put, hm v i v', axpy]
    repeat' split
    all_goals rfl
  let S := star x y z a a' b b' c c' u₁ u₂ u₃ true o p r R
  let D := delta x y z a a' b b' c c' u₁ u₂ u₃ true o p r R
  have hS : ∀ v, Space S v ↔ (v x = v y ∧ v a = v a') ∧ (v y = v z ∧ v b = v b') ∧
      (v z = v x ∧ v c = v c') ∧ Space R v := by
    intro v; simp only [S, star, space_cons, Coloured.Flat, if_true]
  have hD : ∀ v, Space D v ↔ (v b = v x ∧ v y = v c') ∧ (v c = v y ∧ v z = v a') ∧
      (v a = v z ∧ v x = v b') ∧ Space R v := by
    intro v; simp [D, delta, space_cons, Coloured.Flat]
  have qS : ∀ v v', goeritz S v v' = pm u₁ * ((v x - v a) * (v' x - v' a)) +
      (pm u₂ * ((v y - v b) * (v' y - v' b)) + (pm u₃ * ((v z - v c) * (v' z - v' c)) +
      goeritz R v v')) := by
    intro v v'; simp only [S, star, goeritz, Coloured.term, Coloured.sign, pm]
    cases u₁ <;> cases u₂ <;> cases u₃ <;> rfl
  have qD : ∀ v v', goeritz D v v' = -pm u₁ * ((v c' - v x) * (v' c' - v' x)) +
      (-pm u₂ * ((v a' - v y) * (v' a' - v' y)) + (-pm u₃ * ((v b' - v z) * (v' b' - v' z)) +
      goeritz R v v')) := by
    intro v v'; simp only [D, delta, goeritz, Coloured.term, Coloured.sign, pm]
    cases u₁ <;> cases u₂ <;> cases u₃ <;> simp
  have he : (e = 1 ∨ e = -1) := by
    revert hu; simp only [e, Mixed, pm]
    cases u₁ <;> cases u₂ <;> cases u₃ <;> decide +kernel
  have down : ∀ v, Space S v → Space D (f v) ∧
      goeritz S v v = goeritz D (f v) (f v) + e * (l v * l v) := by
    intro v hv
    rw [hS] at hv
    constructor
    · rw [hD]
      simp only [f, Px, Py, Pz, Pn _ ha, Pn _ ha', Pn _ hb, Pn _ hb', Pn _ hc, Pn _ hc']
      refine ⟨⟨trivial, by grind⟩, ⟨trivial, by grind⟩, ⟨trivial, by grind⟩, ?_⟩
      exact (space_agree (PR _ _ _ _)).mpr hv.2.2.2
    · rw [qS, qD]
      simp only [f, Px, Py, Pz, Pn _ ha', Pn _ hb', Pn _ hc', goeritz_agree (PR _ _ _ _) (PR _ _ _ _)]
      revert hu; simp only [l, m, e, Mixed, pm]
      cases u₁ <;> cases u₂ <;> cases u₃ <;> simp <;> grind
  have up : ∀ v, Space D v → Space S (g v) ∧ goeritz S (g v) (g v) = goeritz D v v ∧
      goeritz S (g v) t = 0 := by
    intro v hv
    rw [hD] at hv
    refine ⟨?_, ?_, ?_⟩
    · rw [hS]
      simp only [g, Px, Py, Pz, Pn _ ha, Pn _ ha', Pn _ hb, Pn _ hb', Pn _ hc, Pn _ hc']
      refine ⟨⟨trivial, by grind⟩, ⟨trivial, by grind⟩, ⟨trivial, by grind⟩, ?_⟩
      exact (space_agree (PR _ _ _ _)).mpr hv.2.2.2
    · rw [qS, qD]
      simp only [g, Px, Py, Pz, Pn _ ha, Pn _ hb, Pn _ hc, goeritz_agree (PR _ _ _ _) (PR _ _ _ _)]
      revert hu; simp only [m, e, Mixed, pm]
      cases u₁ <;> cases u₂ <;> cases u₃ <;> simp <;> grind
    · rw [qS]
      simp only [g, t, Px, Py, Pz, Pn _ ha, Pn _ hb, Pn _ hc,
        goeritz_agree (PR _ _ _ _) (PR _ _ _ _), goeritz_zero']
      revert hu; simp only [m, e, Mixed, pm]
      cases u₁ <;> cases u₂ <;> cases u₃ <;> simp <;> grind
  have ht : Space S t := by
    rw [hS]
    simp only [t, Px, Py, Pz, Pn _ ha, Pn _ ha', Pn _ hb, Pn _ hb', Pn _ hc, Pn _ hc']
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
      (space_agree (PR _ _ _ _)).mpr (space_zero R)⟩
  have htt : goeritz S t t = e := by
    rw [qS]
    simp only [t, Px, Py, Pz, Pn _ ha, Pn _ hb, Pn _ hc,
      goeritz_agree (PR _ _ _ _) (PR _ _ _ _), goeritz_zero]
    grind
  have hcorr : ((corrOf S - corrOf D : Int) : Rat) = e := by
    have : corrOf S - corrOf D = (if u₁ then 1 else -1) + (if u₂ then 1 else -1) +
        (if u₃ then 1 else -1) := by
      simp only [S, D, star, delta, corr_cons, Coloured.corr, Coloured.sign]
      cases u₁ <;> cases u₂ <;> cases u₃ <;> cases o <;> cases p <;> cases r <;> simp <;> omega
    rw [this]; simp only [e, pm]
    cases u₁ <;> cases u₂ <;> cases u₃ <;> decide +kernel
  rcases he with he | he
  · have hc1 : corrOf S = corrOf D + 1 := by
      rw [he] at hcorr; have : corrOf S - corrOf D = 1 := by exact_mod_cast hcorr
      omega
    refine signature_of_exceeds (a := 1) (b := 0) (split_square
      (V := Space S) (V' := Space D) (l := l) (z := t)
      (space_closed _) (space_closed _) hf hg hl ?_ up ht ?_) (by simpa using hc1)
    · intro v hv; refine ⟨(down v hv).1, ?_⟩; have := (down v hv).2; rw [he] at this
      simp only [form]; rw [this]; grind
    · show 0 < goeritz S t t; rw [htt, he]; decide
  · have hc1 : corrOf S = corrOf D - 1 := by
      rw [he] at hcorr; have : corrOf S - corrOf D = -1 := Rat.intCast_inj.mp (by rw [hcorr]; rfl)
      omega
    refine signature_of_exceeds (a := 0) (b := 1) (Exceeds.flip (split_square
      (V := Space S) (V' := Space D) (l := l) (z := t)
      (space_closed _) (space_closed _) hf hg hl ?_ ?_ ht ?_)) (by simpa using hc1)
    · intro v hv; refine ⟨(down v hv).1, ?_⟩; have := (down v hv).2; rw [he] at this
      simp only [Form.neg, form]; rw [this]; grind
    · intro v hv; have := up v hv; refine ⟨this.1, ?_, ?_⟩ <;> simp only [Form.neg, form]
      · rw [this.2.1]
      · rw [this.2.2]; rfl
    · show 0 < -goeritz S t t; rw [htt, he]; decide

theorem half_turns (A B C : Coloured) (R : List Coloured) :
    Same (A :: B :: C :: R) (A.turn.turn :: B.turn.turn :: C.turn.turn :: R) := by
  have rotate : ∀ X Y Z : Coloured, Same (X :: Y :: Z :: R) (Y :: Z :: X.turn.turn :: R) :=
    fun X Y Z => .trans (.turn _ _) (.trans (.turn _ _) (.perm (by
      exact (List.Perm.swap _ _ _).trans (.cons _ (List.Perm.swap _ _ _)))))
  exact .trans (rotate _ _ _) (.trans (rotate _ _ _) (rotate _ _ _))

theorem triangle (hx : Fresh R x) (hy : Fresh R y) (hz : Fresh R z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hout : ∀ n ∈ [a, a', b, b', c, c'], n ≠ x ∧ n ≠ y ∧ n ≠ z) (hu : Mixed u₁ u₂ u₃) (s : Int) :
    Signature (star x y z a a' b b' c c' u₁ u₂ u₃ w o p r R) s ↔
    Signature (delta x y z a a' b b' c c' u₁ u₂ u₃ w o p r R) s := by
  cases w with
  | true => exact triangle_white hx hy hz hxy hyz hxz hout hu s
  | false =>
    -- after a half turn, the move from the black face is the move back to a white one
    have h1 := (half_turns ⟨x, y, a, a', u₁, false, o, p⟩ ⟨y, z, b, b', u₂, false, !p, r⟩
      ⟨z, x, c, c', u₃, false, !r, !o⟩ R).signature (s := s)
    have h2 := (half_turns ⟨c', b, x, y, u₁, true, o, p⟩ ⟨a', c, y, z, u₂, true, !p, r⟩
      ⟨b', a, z, x, u₃, true, !r, !o⟩ R).signature (s := s)
    have h3 := triangle_white (a := c') (a' := b) (b := a') (b' := c) (c := b') (c' := a)
      (o := !o) (p := !p) (r := !r) hx hy hz hxy hyz hxz
      (fun n hn => hout n (by simp only [List.mem_cons, List.not_mem_nil, or_false] at *; omega))
      hu s
    simp only [star, delta, Coloured.turn, Bool.not_not, Bool.not_true, Bool.not_false] at *
    rw [h1, h2, h3]

end KnotCert
