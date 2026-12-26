import KnotCert.Open
import KnotCert.Evaluate

/-!
# One lower bound for a whole family

A row whose crossings all have the sign of the signature, and whose upper and lower sides are
white, can grow without making the signature bound weaker.
-/

namespace KnotCert

/-- The white faces above and below a row put the same number on all its upper edges, and on
all its lower edges. -/
def level (l h : Nat) (ls : List Pair) (x : Vec) : Vec := fun y =>
  if y ∈ ls.map (·.1) then x l else if y ∈ ls.map (·.2) then x h else x y

/-- White above and below, and no correction. -/
def Plainly (b : Bool × Bool × Bool) : Prop := b.1 = true ∧ b.2.1 = b.2.2

theorem level_linear (l h : Nat) (ls : List Pair) : Linear (level l h ls) := by
  intro x r y; funext n; simp only [level, axpy]; split
  · rfl
  · split <;> rfl

theorem fst_mem {ls : List Pair} {y : Nat} (h : y ∈ ls.map (·.1)) : y ∈ flat ls := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩

theorem snd_mem {ls : List Pair} {y : Nat} (h : y ∈ ls.map (·.2)) : y ∈ flat ls := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩

theorem apart {ls : List Pair} (h : (flat ls).Nodup) {y : Nat} (h1 : y ∈ ls.map (·.1)) : y ∉ ls.map (·.2) := by
  induction ls with
  | nil => simp at h1
  | cons p ls ih =>
    rw [flat_cons] at h
    obtain ⟨h2, h3⟩ := List.nodup_cons.mp h
    obtain ⟨h4, h5⟩ := List.nodup_cons.mp h3
    intro h6
    simp only [List.map_cons, List.mem_cons] at h1 h6
    rcases h1 with rfl | h1 <;> rcases h6 with h6 | h6
    · exact h2 (by simp [h6])
    · exact h2 (List.mem_cons_of_mem _ (snd_mem h6))
    · exact h4 (h6 ▸ fst_mem h1)
    · exact ih h5 h1 h6

theorem level_far {M l h : Nat} {ls : List Pair} (hls : NewPairs M ls) (x : Vec) {y : Nat} (hy : y < M) :
    level l h ls x y = x y := by
  have : y ∉ flat ls := fun h => by have := hls.2 y h; omega
  simp only [level]; rw [if_neg fun h => this (fst_mem h), if_neg fun h => this (snd_mem h)]

/-- What a vector in the space looks like along the row. -/
theorem row_space {x : Vec} {r t : Nat} : ∀ {ls : List Pair} {l h : Nat} {bs : Bits},
    bs.length = ls.length + 1 → (∀ b ∈ bs, Plainly b) →
    (Space (paint (row true l h r t ls) bs) x ↔
      x r = x l ∧ x t = x h ∧ ∀ p ∈ ls, x p.1 = x l ∧ x p.2 = x h)
  | [], l, h, [(w, o, p)], _, hb => by
    have : w = true := (hb (w, o, p) (by simp)).1
    subst this
    simp [row, col, paint, Space, Coloured.Flat]; grind
  | [], _, _, [], hl, _ => by simp at hl
  | [], _, _, _ :: _ :: _, hl, _ => by simp at hl
  | _ :: _, _, _, [], hl, _ => by simp at hl
  | (a, b) :: ls, l, h, (w, o, p) :: bs, hl, hb => by
    have : w = true := (hb (w, o, p) (by simp)).1
    subst this
    have ih := row_space (x := x) (r := r) (t := t) (ls := ls) (l := a) (h := b) (bs := bs) (by simpa using hl)
      fun b hb' => hb b (by simp [hb'])
    have e : Space (paint (row true l h r t ((a, b) :: ls)) ((true, o, p) :: bs)) x ↔
        (x l = x a ∧ x b = x h) ∧ Space (paint (row true a b r t ls) bs) x := by
      simp [row, col, paint, Space, Coloured.Flat]
    rw [e, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
      exact ⟨by grind, by grind, ⟨by grind, by grind⟩, fun p hp => by have := h5 p hp; grind⟩
    · rintro ⟨h1, h2, ⟨h3, h4⟩, h5⟩
      exact ⟨⟨by grind, by grind⟩, by grind, by grind, fun p hp => by have := h5 p hp; grind⟩

theorem row_form {x : Vec} {r t : Nat} : ∀ {ls : List Pair} {l h : Nat} {bs : Bits},
    bs.length = ls.length + 1 → (∀ b ∈ bs, Plainly b) →
    x r = x l → x t = x h → (∀ p ∈ ls, x p.1 = x l ∧ x p.2 = x h) →
    goeritz (paint (row true l h r t ls) bs) x x = ((ls.length + 1 : Nat) : Rat) * ((x l - x h) * (x l - x h))
  | [], l, h, [(w, o, p)], _, hb, h1, h2, _ => by
    have : w = true := (hb (w, o, p) (by simp)).1
    subst this
    simp [row, col, paint, goeritz, Coloured.term, Coloured.sign, h2]; grind
  | [], _, _, [], hl, _, _, _, _ => by simp at hl
  | [], _, _, _ :: _ :: _, hl, _, _, _, _ => by simp at hl
  | _ :: _, _, _, [], hl, _, _, _, _ => by simp at hl
  | (a, b) :: ls, l, h, (w, o, p) :: bs, hl, hb, h1, h2, h3 => by
    have : w = true := (hb (w, o, p) (by simp)).1
    subst this
    simp only [List.mem_cons, forall_eq_or_imp] at h3
    obtain ⟨⟨h3, h4⟩, h5⟩ := h3
    have ih := row_form (x := x) (r := r) (t := t) (ls := ls) (l := a) (h := b) (bs := bs) (by simpa using hl)
      (fun b hb' => hb b (by simp [hb'])) (by grind) (by grind) (fun p hp => by have := h5 p hp; grind)
    have e : goeritz (paint (row true l h r t ((a, b) :: ls)) ((true, o, p) :: bs)) x x =
        (x l - x b) * (x l - x b) + goeritz (paint (row true a b r t ls) bs) x x := by
      simp [row, col, paint, goeritz, Coloured.term, Coloured.sign]
    rw [e, ih, h3, h4, List.length_cons]
    have : ((ls.length + 1 + 1 : Nat) : Rat) = ((ls.length + 1 : Nat) : Rat) + 1 := by
      rw [Rat.natCast_add]; rfl
    rw [this]; grind

theorem row_corr {r t : Nat} : ∀ {ls : List Pair} {l h : Nat} {bs : Bits}, (∀ b ∈ bs, Plainly b) →
    total (·.corr) (paint (row true l h r t ls) bs) = 0
  | [], _, _, [], _ => rfl
  | _ :: _, _, _, [], _ => rfl
  | [], l, h, (w, o, p) :: bs, hb => by
    obtain ⟨h1, h2⟩ := hb _ (List.mem_cons_self ..)
    simp only at h1 h2; subst h1 h2
    cases bs <;> simp [row, col, paint, total, Coloured.corr]
  | (a, b) :: ls, l, h, (w, o, p) :: bs, hb => by
    obtain ⟨h1, h2⟩ := hb _ (List.mem_cons_self ..)
    simp only at h1 h2; subst h1 h2
    have ih := row_corr (r := r) (t := t) (ls := ls) (l := a) (h := b) (bs := bs) fun b hb' => hb b (by simp [hb'])
    simp [row, col, paint, total, Coloured.corr] at ih ⊢; exact ih

theorem total_append (f : Coloured → Int) (A B : List Coloured) : total f (A ++ B) = total f A + total f B := by
  induction A with
  | nil => simp [total]
  | cons C A ih => simp only [List.cons_append, total, ih]; omega

theorem goeritz_append (A B : List Coloured) (x y : Vec) : goeritz (A ++ B) x y = goeritz A x y + goeritz B x y := by
  induction A with
  | nil => simp only [List.nil_append, goeritz]; grind
  | cons C A ih => simp only [List.cons_append, goeritz, ih]; grind

theorem space_append {A B : List Coloured} {x : Vec} : Space (A ++ B) x ↔ Space A x ∧ Space B x := by
  simp only [Space, List.mem_append]
  exact ⟨fun h => ⟨fun C hC => h C (.inl hC), fun C hC => h C (.inr hC)⟩, fun h C hC => hC.elim (h.1 C) (h.2 C)⟩

/-- Moving a vector from one row to another of any length. -/
theorem level_space {P : List Coloured} {M l h r t : Nat} {ls ls' : List Pair} {bs bs' : Bits} {x : Vec}
    (hP : ∀ C ∈ P, C.a < M ∧ C.b < M ∧ C.c < M ∧ C.d < M) (hl : l < M) (hh : h < M) (hr : r < M) (ht : t < M)
    (h1 : bs.length = ls.length + 1) (h2 : bs'.length = ls'.length + 1)
    (b1 : ∀ b ∈ bs, Plainly b) (b2 : ∀ b ∈ bs', Plainly b) (hls : NewPairs M ls')
    (hx : Space (P ++ paint (row true l h r t ls) bs) x) :
    Space (P ++ paint (row true l h r t ls') bs') (level l h ls' x) ∧
      goeritz P (level l h ls' x) (level l h ls' x) = goeritz P x x ∧
      goeritz (paint (row true l h r t ls') bs') (level l h ls' x) (level l h ls' x) =
        ((ls'.length + 1 : Nat) : Rat) * ((x l - x h) * (x l - x h)) ∧
      goeritz (paint (row true l h r t ls) bs) x x = ((ls.length + 1 : Nat) : Rat) * ((x l - x h) * (x l - x h)) := by
  have far : ∀ y < M, level l h ls' x y = x y := fun y hy => level_far hls x hy
  obtain ⟨s1, s2⟩ := space_append.mp hx
  obtain ⟨r1, r2, r3⟩ := (row_space h1 b1).mp s2
  have in' : ∀ p ∈ ls', level l h ls' x p.1 = level l h ls' x l ∧ level l h ls' x p.2 = level l h ls' x h := by
    intro p hp
    rw [far l hl, far h hh]
    have m1 : p.1 ∈ ls'.map (·.1) := List.mem_map_of_mem hp
    have m2 : p.2 ∈ ls'.map (·.2) := List.mem_map_of_mem hp
    constructor
    · simp only [level]; rw [if_pos m1]
    · simp only [level]; rw [if_neg fun h => apart hls.1 h m2, if_pos m2]
  have e1 : level l h ls' x r = level l h ls' x l := by rw [far r hr, far l hl, r1]
  have e2 : level l h ls' x t = level l h ls' x h := by rw [far t ht, far h hh, r2]
  refine ⟨space_append.mpr ⟨fun C hC => ?_, (row_space h2 b2).mpr ⟨e1, e2, in'⟩⟩, ?_, ?_, ?_⟩
  · have := s1 C hC
    obtain ⟨c1, c2, c3, c4⟩ := hP C hC
    simpa only [Coloured.Flat, far _ c1, far _ c2, far _ c3, far _ c4] using this
  · clear s1 s2 hx
    induction P with
    | nil => rfl
    | cons C P ih =>
      obtain ⟨c1, c2, c3, c4⟩ := hP C (by simp)
      simp only [goeritz, Coloured.term, far _ c1, far _ c3, ih fun D hD => hP D (by simp [hD])]
  · rw [row_form h2 b2 e1 e2 in', far l hl, far h hh]
  · exact row_form h1 b1 r1 r2 r3

theorem paint_lt {M : Nat} : ∀ {d : Diagram} {bits : Bits}, (∀ x ∈ labels d, x < M) →
    ∀ C ∈ paint d bits, C.a < M ∧ C.b < M ∧ C.c < M ∧ C.d < M
  | [], _, _, C, hC => by simp [paint] at hC
  | _ :: _, [], _, C, hC => by simp [paint] at hC
  | (a, b, c, e) :: d, (w, o, p) :: bits, h, C, hC => by
    simp only [labels_cons, List.mem_cons, forall_eq_or_imp] at h
    simp only [paint, List.mem_cons] at hC
    rcases hC with rfl | hC
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · exact paint_lt h.2.2.2.2 C hC

/-- The bits of the row, for the shortest row, are as `Plainly` asks. -/
def rowPlain (T : Temp) (L : Layout) : Bool :=
  (L.bits.drop T.rest.length).all fun b => b.1 && b.2.1 == b.2.2

/-- Evidence for the shortest row bounds the unknotting number for every row of the same parity. -/
theorem Temp.needs {T : Temp} {M : Nat} {ls0 : List Pair} {L : Layout} {vs : List (List Int)}
    {ks : List (Nat × Nat)} {paths : List (List Nat)} {m : Nat}
    (hok : T.ok true M ls0 L = true) (h : bounds (T.fill true ls0) L 1 vs ks paths m = true)
    (hrow : rowPlain T L = true) (hks : ks.all (fun p => p.1 < M && p.2 < M) = true)
    (h0 : NewPairs M ls0) {ls : List Pair} (hls : NewPairs M ls) (hp : Same2 ls0.length ls.length)
    {n : Nat} (hn : Unknots (T.fill true ls) n) : m ≤ n := by
  simp only [Temp.ok, Bool.and_eq_true] at hok
  obtain ⟨hR, hl, hh, hr, ht⟩ := Temp.below_iff.mp hok.2
  obtain ⟨bx, b, bz0, e1, e2, H⟩ := Temp.all hok.1 hok.2 h0
  obtain ⟨bz, G, _, hb⟩ := H ls hls hp
  obtain ⟨L', e3, hL'⟩ := G.fits
  have hb0 : ∀ c ∈ b :: bz0, Plainly c := by
    intro c hc
    simp only [rowPlain, e1, List.drop_left' e2, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
    exact hrow c hc
  have hb1 : ∀ c ∈ b :: bz, Plainly c := by
    have h1 := hb0 b (by simp)
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h1
    · refine hb Plainly h1 ?_ (fun x hx => hb0 x (by simp [hx])) c hc
      obtain ⟨w, o, p⟩ := b
      obtain ⟨h2, h3⟩ := h1
      simp only at h2 h3; subst h2 h3; exact ⟨rfl, rfl⟩
  have l0 : (b :: bz0).length = ls0.length + 1 := by
    have := (good_of_quick hok.1).len
    rw [e1, Temp.fill, List.length_append, List.length_append, row_length] at this; omega
  have l1 : (b :: bz).length = ls.length + 1 := by
    have := G.len
    rw [Temp.fill, List.length_append, List.length_append, row_length] at this; omega
  let P := paint T.rest bx
  have a0 : paint (T.fill true ls0) L.bits = P ++ paint (row true T.l T.h T.r T.t ls0) (b :: bz0) := by
    rw [e1]; exact paint_append _ _ _ _ e2
  have a1 : paint (T.fill true ls) L'.bits = P ++ paint (row true T.l T.h T.r T.t ls) (b :: bz) := by
    rw [e3]; exact paint_append _ _ _ _ e2
  have hP := paint_lt (bits := bx) hR
  simp only [bounds, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [a0] at h2 h3 h4
  have p0 : Pos (Space (paint (T.fill true ls0) L.bits)) (form (paint (T.fill true ls0) L.bits)) vs.length := by
    rw [a0]
    exact pos_of_independent (F := form _) (e := 1) (fun v w => by
      show goeritz _ _ _ = _; rw [goeritz_vec, Int.one_mul]) vs h3 fun _ _ h => h
  have sq : ∀ x : Vec, 0 ≤ (x T.l - x T.h) * (x T.l - x T.h) := fun x => square_nonneg _
  have p1 : Pos (Space (paint (T.fill true ls) L'.bits)) (form (paint (T.fill true ls) L'.bits)) vs.length := by
    rw [a0] at p0; rw [a1]
    refine Pos.mono _ (space_closed _) (space_closed _) (level_linear T.l T.h ls) (fun x hx =>
      (level_space hP hl hh hr ht l0 l1 hb0 hb1 hls hx).1) (fun x hx => ?_) p0
    obtain ⟨_, g1, g2, g3⟩ := level_space hP hl hh hr ht l0 l1 hb0 hb1 hls hx
    show goeritz _ x x ≤ goeritz _ _ _
    rw [goeritz_append, goeritz_append, g1, g2, g3]
    have h5 : ((ls0.length + 1 : Nat) : Rat) ≤ ((ls.length + 1 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (by have := hp.1; omega)
    have := Rat.mul_nonneg (a := ((ls.length + 1 : Nat) : Rat) - ((ls0.length + 1 : Nat) : Rat)) (by grind) (sq x)
    grind
  have hd : ∀ x, Space (paint (T.fill true ls) L'.bits) x → (∀ p ∈ ks, x p.1 = x p.2) →
      0 ≤ goeritz (paint (T.fill true ls) L'.bits) x x := by
    intro x hx hk
    rw [a1] at hx ⊢
    have back := (level_space hP hl hh hr ht l1 l0 hb1 hb0 h0 hx).1
    have far : ∀ y < M, level T.l T.h ls0 x y = x y := fun y hy => level_far h0 x hy
    have hs := held_spec h2 back fun k hk' => by
      have := List.all_eq_true.mp hks k hk'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      rw [far _ this.1, far _ this.2]; exact hk k hk'
    have g3 := (level_space hP hl hh hr ht l1 l1 hb1 hb1 hls hx).2.2.2
    rw [goeritz_append, g3]
    have n1 := goeritz_nonneg (e := 1) rfl x P fun C hC => by
      have := hs C (List.mem_append_left _ hC)
      rwa [far _ (hP C hC).1, far _ (hP C hC).2.2.1] at this
    have n2 := Rat.mul_nonneg (a := ((ls.length + 1 : Nat) : Rat)) (Rat.natCast_nonneg) (sq x)
    simp at n1; grind
  obtain ⟨p, q, hp', hq, h5, _⟩ := exists_signature_ge (paint (T.fill true ls) L'.bits) p1 (q₀ := 0) trivial
  have q0 := pos_le_conditions ks (space_closed _) (fun x hx hk => by
    show -goeritz _ _ _ ≤ 0; have := hd x hx hk; grind) hq.1
  have c0 : total (·.corr) (paint (T.fill true ls) L'.bits) =
      total (·.corr) (P ++ paint (row true T.l T.h T.r T.t ls0) (b :: bz0)) := by
    rw [a1, total_append, total_append, row_corr hb0, row_corr hb1]
  have := signature_bound hL' (s := p - q - total (·.corr) (paint (T.fill true ls) L'.bits))
    ⟨p, q, hp', hq, by omega⟩ hn
  omega

end KnotCert
