import KnotCert.Tangles

/-!
# When the partner needs two changes

Colour a tangle `X` so that the regions above and below it are white. `Slope X N` says that some numbering of the
white regions, 1 below and 0 above, is orthogonal to every numbering that gives these two regions the same number, and
that the Goeritz form has the value `-N` there. A row of `n` crossings has slope `n`.

`Temp.needs_slope`: put `X` into a template that passes the finite check `Temp.steep`. If `tie X` is the round unknot and
`N ≤ -j`, then the knot needs at least `m` changes. The reason is that the Goeritz form splits into two parts. One is that
of `tie X`, with signature 0, and the other is that of the template with `-N` times a square added.
-/

namespace KnotCert

/-! ## Forms that split -/

def Form.pull (F : Form) (f : Vec → Vec) (hf : Linear f) : Form where
  val x y := F.val (f x) (f y)
  lin x r y z := by rw [hf, F.lin]
  symm x y := F.symm _ _

/-- Positive parts of two orthogonal pieces add up. -/
theorem Pos.sum {V W : Vec → Prop} {F G : Form} {g : Vec → Vec} (hV : Closed V) (hW : Closed W) (hg : Linear g)
    {k₂ : Nat} (h2 : Pos W G k₂) : ∀ {k₁ : Nat} {U : Vec → Prop} {f : Vec → Vec} (hf : Linear f), Closed U →
    (∀ x, U x → V (f x)) → (∀ y, W y → V (g y) ∧ G.val y y ≤ F.val (g y) (g y)) →
    (∀ x, U x → ∀ y, W y → F.val (f x) (g y) = 0) → Pos U (F.pull f hf) k₁ → Pos V F (k₁ + k₂)
  | 0, _, _, _, _, _, h', _, _ => by
    rw [Nat.zero_add]
    exact Pos.mono k₂ hW hV hg (fun y hy => (h' y hy).1) (fun y hy => (h' y hy).2) h2
  | k₁ + 1, U, f, hf, hU, h, h', ho, ⟨v, hv, hpos, hrest⟩ => by
    rw [Nat.add_right_comm]
    refine ⟨f v, h v hv, hpos, ?_⟩
    refine Pos.sum (hV.perp F (f v)) hW hg h2 hf (hU.perp (F.pull f hf) v) (fun x hx => ⟨h x hx.1, hx.2⟩)
      (fun y hy => ⟨⟨(h' y hy).1, by rw [F.symm]; exact ho v hv y hy⟩, (h' y hy).2⟩) (fun x hx => ho x hx.1) hrest

theorem Closed.conditions {V : Vec → Prop} (hV : Closed V) (ks : List (Nat × Nat)) :
    Closed fun x => V x ∧ ∀ p ∈ ks, x p.1 = x p.2 := by
  intro x r y hx hy
  exact ⟨hV _ _ _ hx.1 hy.1, fun p hp => by simp only [axpy, hx.2 p hp, hy.2 p hp]⟩

theorem Pos.conditions {F : Form} : ∀ (ks : List (Nat × Nat)) {V : Vec → Prop} {k : Nat}, Closed V →
    Pos V F (k + ks.length) → Pos (fun x => V x ∧ ∀ p ∈ ks, x p.1 = x p.2) F k
  | [], _, k, hV, h => Pos.congr hV (hV.conditions []) (fun x hx => ⟨⟨hx, by simp⟩, by grind⟩) h
  | p :: ks, V, k, hV, h => by
    have hl : Functional fun v => v p.1 - v p.2 := by intro v t v'; simp only [axpy]; grind
    have := Pos.conditions ks (hV.kernel hl) (Pos.kernel (k + ks.length) hV hl h)
    refine Pos.congr ((hV.kernel hl).conditions ks) (hV.conditions _) (fun x hx => ⟨⟨hx.1.1, fun q hq => ?_⟩, by grind⟩) this
    rcases List.mem_cons.mp hq with rfl | hq
    · have := hx.1.2; grind
    · exact hx.2 q hq

/-! ## The slope of a tangle -/

/-- `bits` colour the corners of the tangle like a chessboard, white above and below. -/
def Shaded (X : Diagram) (bits : Bits) : Prop :=
  bits.length = X.length ∧
  (∀ s < 4 * X.length, ∀ t < 4 * X.length, s ≠ t → edge X s = edge X t → (endAt bits t).1 = !(endAt bits s).1) ∧
  ∀ s < 4 * X.length, edge X s < 4 → (endAt bits s).1 = (edge X s == 0 || edge X s == 3)

/-- `N` is the slope of the tangle: see the top of this file. `z` is the numbering. The last condition says that the
ends below the tangle lie on one white region, and those above it too. -/
def Slope (X : Diagram) (N : Rat) : Prop :=
  ∃ bits z, Shaded X bits ∧ Space (paint X bits) z ∧ (z 0 = 1 ∧ z 1 = 0 ∧ z 2 = 1 ∧ z 3 = 0) ∧
    (∀ y, Space (paint X bits) y → y 0 = y 1 → goeritz (paint X bits) z y = 0) ∧ goeritz (paint X bits) z z = -N ∧
    ∀ y, Space (paint X bits) y → y 0 = y 2 ∧ y 1 = y 3

theorem same_white : ∀ {d : Diagram} {A B : Bits}, A.length = d.length → B.length = d.length →
    (∀ s < 4 * d.length, (endAt A s).1 = (endAt B s).1) → ∀ x : Vec,
    (Space (paint d A) x ↔ Space (paint d B) x) ∧ ∀ y : Vec, goeritz (paint d A) x y = goeritz (paint d B) x y
  | [], _, _, _, _, _, x => by simp [paint]
  | _ :: _, [], _, h, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _, _ => by simp at h
  | (a, b, c, e) :: d, (w, o, p) :: A, (w', o', p') :: B, h1, h2, h, x => by
    have h0 : w = w' := h 0 (by simp)
    subst h0
    have ih := same_white (d := d) (A := A) (B := B) (by simpa using h1) (by simpa using h2) (fun s hs => by
      have := h (4 + s) (by simp only [List.length_cons]; omega)
      have e1 : endAt ((w, o, p) :: A) (4 + s) = endAt A s := endAt_right [(w, o, p)] A s
      have e2 : endAt ((w, o', p') :: B) (4 + s) = endAt B s := endAt_right [(w, o', p')] B s
      rwa [e1, e2] at this) x
    refine ⟨?_, fun y => ?_⟩
    · simp only [paint, space_cons, ih.1]; rfl
    · simp only [paint, goeritz, ih.2 y]; rfl

/-- There is only one such colouring. -/
theorem Fitting.shaded {X : Diagram} {c o₁ o₂ : Bool} {zb bits : Bits} (hX : Fitting around X c o₁ o₂ zb)
    (h : Shaded X bits) : ∀ s < 4 * X.length, (endAt zb s).1 = (endAt bits s).1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hc : c = true := by have := hX.tone_in; simpa [around] using this
  subst hc
  obtain ⟨g, g1, g2, _⟩ := hX.walk
  have ends : ∀ s < 4 * X.length, edge X s < 4 → (endAt zb s).1 = (endAt bits s).1 := fun s hs he => by
    rw [hX.ends s hs he, h3 s hs he]
    have : edge X s = 0 ∨ edge X s = 1 ∨ edge X s = 2 ∨ edge X s = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> rfl
  have two : ∀ (b : Bits) s, (endAt b (round s 2)).1 = (endAt b s).1 := fun b s => by rw [endAt_two]
  obtain ⟨s₀, hs₀, he₀⟩ := hX.tangle.place (e := 0) (by omega)
  have start : ∃ a ∈ g, (endAt zb a).1 = (endAt bits a).1 := by
    rcases List.mem_append.mp (g2.mem_iff.mpr (List.mem_range.mpr hs₀)) with h | h
    · exact ⟨s₀, h, ends s₀ hs₀ (by omega)⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact ⟨a, ha, by rw [← two zb, ← two bits]; exact ends _ hs₀ (by omega)⟩
  obtain ⟨a, ha, haa⟩ := start
  have all := g1.keep (P := fun s => (endAt zb s).1 = (endAt bits s).1) (fun a b hab h => by
    obtain ⟨p1, p2, p3, p4⟩ := hab
    by_cases he : edge X (round a 2) < 4
    · rw [if_pos he] at p4
      exact ends b p2 (by rw [p4]; exact (across_fine _ he).1)
    · rw [if_neg he] at p4
      rw [hX.mates _ (round_lt p1) b p2 p3 p4.symm, h2 _ (round_lt p1) b p2 p3 p4.symm, two bits, ← h, ← two zb]; rfl) ha haa
  intro s hs
  rcases List.mem_append.mp (g2.mem_iff.mpr (List.mem_range.mpr hs)) with h | h
  · exact all s h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    rw [two, two]; exact all a ha

/-! ## The template -/

/-- `j` crossings from the region below the gap to the region above it, all counted with a plus. They stand for a
tangle of slope `-j`. -/
def Temp.bars (T : Temp) (j : Nat) : List Coloured := List.replicate j ⟨T.l, T.r, T.t, T.h, true, true, true, true⟩

theorem bars_form (T : Temp) (x : Vec) (h : x T.h = x T.t) : ∀ j : Nat,
    goeritz (T.bars j) x x = (j : Rat) * ((x T.l - x T.h) * (x T.l - x T.h))
  | 0 => by simp [Temp.bars, goeritz]
  | j + 1 => by
    have ih := bars_form T x h j
    have e : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    simp only [Temp.bars, List.replicate_succ, goeritz] at ih ⊢
    rw [ih, e]; simp [Coloured.term, Coloured.sign, h]; grind

/-- What a template has to satisfy. The vectors, conditions and paths are as in `bounds`, and `low` and `high` are paths
through white corners that join the two lower ends and the two upper ends outside the tangle. -/
def Temp.steep (T : Temp) (M j : Nat) (vs : List (List Int)) (ks : List (Nat × Nat)) (paths : List (List Nat))
    (low high : List Nat) (m : Nat) : Bool :=
  T.ways.seals around T M && ks.all (fun p => p.1 < M && p.2 < M) &&
  [true, false].all fun o₁ => [true, false].all fun o₂ =>
    let A := paint T.rest (T.ways.tints T.rest.length true o₁ o₂)
    held 1 ks paths A && independent 1 (A ++ T.bars j) vs && decide (2 * (m : Int) - 1 ≤ vs.length - ks.length - total (·.corr) A) &&
      (low.head? == some T.l && low.getLast? == some T.r && isPath (corners true A) low) &&
      (high.head? == some T.h && high.getLast? == some T.t && isPath (corners true A) high)

theorem level_path {A : List Coloured} {x : Vec} (hx : Space A x) {p : List Nat} {a b : Nat} (h1 : p.head? = some a)
    (h2 : p.getLast? = some b) (h3 : isPath (corners true A) p = true) : x a = x b := by
  cases p with
  | nil => simp at h1
  | cons z Z =>
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    exact (path_const (fun y hy => corners_const (w := true) (o := true) (by rw [flip_true]; exact hx) y hy) _ Z h3 _
      (List.mem_of_getLast? h2)).symm

/-- A numbering of the outside, continued into the tangle. -/
def into (T : Temp) (M : Nat) (z : Vec) (w : Vec) : Vec := fun n =>
  if n < M then w n else w T.h + (w T.l - w T.h) * z (n - M)

/-- A numbering of `tie X`, continued to the outside. -/
def beyond (M : Nat) (y : Vec) : Vec := fun n => if n < M then y 0 else y (3 + (n - M))

/-- What is left of a numbering after taking off its part along `z`. -/
def within (T : Temp) (M : Nat) (z : Vec) (x : Vec) : Vec := fun n =>
  if n < 3 then x T.h else x (M + (n - 3)) - (x T.l - x T.h) * z (n - 3)

theorem into_linear (T : Temp) (M : Nat) (z : Vec) : Linear (into T M z) := by
  intro x r y; funext n; simp only [into, axpy]; split <;> grind
theorem beyond_linear (M : Nat) : Linear (beyond M) := by
  intro x r y; funext n; simp only [beyond, axpy]; split <;> rfl
theorem within_linear (T : Temp) (M : Nat) (z : Vec) : Linear (within T M z) := by
  intro x r y; funext n; simp only [within, axpy]; split <;> grind

/-! ## The bound -/

theorem agree_goeritz {X : Diagram} {bits : Bits} {x x' y y' : Vec} (h : ∀ n ∈ labels X, x n = x' n)
    (h' : ∀ n ∈ labels X, y n = y' n) (hl : bits.length = X.length) :
    goeritz (paint X bits) x y = goeritz (paint X bits) x' y' ∧ (Space (paint X bits) x ↔ Space (paint X bits) x') := by
  have ag : ∀ {x x' : Vec}, (∀ n ∈ labels X, x n = x' n) → Agree (paint X bits) x x' := fun h C hC => by
    obtain ⟨h1, h2, h3, h4⟩ := mem_labels (paint_plain X bits hl) hC
    exact ⟨h _ h1, h _ h2, h _ h3, h _ h4⟩
  exact ⟨goeritz_agree (ag h) (ag h'), space_agree (ag h)⟩

theorem goeritz_const (A : List Coloured) (r : Rat) (y : Vec) : goeritz A (fun _ => r) y = 0 := by
  induction A with
  | nil => rfl
  | cons C R ih => simp only [goeritz, ih, Coloured.term]; grind

theorem space_const (A : List Coloured) (r : Rat) : Space A fun _ => r := by
  intro C _; simp [Coloured.Flat]

/-- The tangle with its ends joined keeps the colours that it has in the template. -/
theorem Fitting.shut {X : Diagram} {c o₁ o₂ c' o₁' o₂' : Bool} {zb zb' : Bits} (h : Fitting around X c o₁ o₂ zb)
    (h' : Fitting KnotCert.shut X c' o₁' o₂' zb') : Fitting KnotCert.shut X c o₁ o₂ zb :=
  ⟨h.tangle, h.len, by cases c <;> simp [KnotCert.shut], h.walk, h.mates, h.ends, h'.faces⟩

theorem Temp.needs_slope {T : Temp} {M j : Nat} {vs : List (List Int)} {ks : List (Nat × Nat)} {paths : List (List Nat)}
    {low high : List Nat} {m : Nat} (hT : T.steep M j vs ks paths low high m = true) {X : Diagram} (hX : IsTangle X)
    (hK : IsKnot (T.plug M X)) (hD : IsKnot (tie X)) (h0 : Unknots (tie X) 0) {N : Rat} (hS : Slope X N) (hN : N ≤ -(j : Rat))
    {n : Nat} (hn : Unknots (T.plug M X) n) : m ≤ n := by
  simp only [Temp.steep, Bool.and_eq_true] at hT
  obtain ⟨⟨hseal, hks⟩, hall⟩ := hT
  have hok : T.ways.ok around T M = true := by
    have := hseal; simp only [Ways.seals, Bool.and_eq_true] at this; exact this.1
  obtain ⟨c, o₁, o₂, zb, f⟩ := split around_fine hok hX hK
  obtain ⟨_, _, _, _, f₁⟩ := tie_fits hX hD
  have f' := f.shut f₁
  clear f₁
  obtain ⟨bits, z, hsh, hz, ⟨z0, z1, z2, z3⟩, hharm, hzz, hlev⟩ := hS
  have hw := f.shaded hsh
  have same := same_white f.len hsh.1 hw
  have hc : c = true := by have := f.tone_in; simpa [around] using this
  subst hc
  have := List.all_eq_true.mp (List.all_eq_true.mp hall o₁ (by cases o₁ <;> simp)) o₂ (by cases o₂ <;> simp)
  clear hall
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, ⟨l1, l2⟩, l3⟩, ⟨u1, u2⟩, u3⟩ := this
  -- the two diagrams, coloured
  obtain ⟨L, e1, hL⟩ := f.fits around_fine hseal
  have hA : (T.ways.tints T.rest.length true o₁ o₂).length = T.rest.length := tints_length ..
  generalize T.ways.tints T.rest.length true o₁ o₂ = A at *
  obtain ⟨L', e2, hL'⟩ := f'.fits shut_fine (T := ⟨[], 0, 0, 2, 2⟩) (M := 3) (W := Temp.ways ⟨[], 0, 0, 2, 2⟩) (by decide +kernel)
  replace hL' : L'.fits (tie X) = true := hL'
  have e2 : L'.bits = zb := by
    have hl : ((Temp.ways ⟨[], 0, 0, 2, 2⟩).tints 0 true o₁ o₂) = [] := List.eq_nil_of_length_eq_zero (tints_length ..)
    rw [e2]; show Ways.tints _ 0 _ _ _ ++ zb = zb; rw [hl]; rfl
  obtain ⟨tR, tl, th, tr, tt⟩ := Temp.below_iff.mp (seals_below hseal)
  let Z := paint X bits
  let P := paint T.rest A
  let ν : Nat → Nat := Temp.name ⟨[], 0, 0, 2, 2⟩ 3
  have a1 : paint (T.plug M X) L.bits = P ++ (paint X zb).map (·.map (T.name M)) := by
    rw [e1, Temp.plug, paint_append _ _ _ _ hA, paint_map]
  have a2 : paint (tie X) L'.bits = (paint X zb).map (·.map ν) := by
    rw [e2, tie, Temp.plug, List.nil_append, paint_map]
  have sV : ∀ x, Space (paint (T.plug M X) L.bits) x ↔ Space P x ∧ Space Z (fun n => x (T.name M n)) := fun x => by
    rw [a1, space_append, space_map, (same _).1]
  have gV : ∀ x y, goeritz (paint (T.plug M X) L.bits) x y =
      goeritz P x y + goeritz Z (fun n => x (T.name M n)) (fun n => y (T.name M n)) := fun x y => by
    rw [a1, goeritz_append, goeritz_map, (same _).2]
  have sW : ∀ x, Space (paint (tie X) L'.bits) x ↔ Space Z (fun n => x (ν n)) := fun x => by rw [a2, space_map, (same _).1]
  have gW : ∀ x y, goeritz (paint (tie X) L'.bits) x y = goeritz Z (fun n => x (ν n)) (fun n => y (ν n)) := fun x y => by
    rw [a2, goeritz_map, (same _).2]
  have cV : total (·.corr) (paint (T.plug M X) L.bits) = total (·.corr) P + total (·.corr) (paint X zb) := by
    rw [a1, total_append, (total_map _ (fun _ => 0) _).2.2]
  have cW : total (·.corr) (paint (tie X) L'.bits) = total (·.corr) (paint X zb) := by
    rw [a2, (total_map _ (fun _ => 0) _).2.2]
  have ends : ∀ n, n < 4 → n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := fun n h => by omega
  have agP : ∀ {x x' y y' : Vec}, (∀ n < M, x n = x' n) → (∀ n < M, y n = y' n) →
      goeritz P x y = goeritz P x' y' ∧ (Space P x ↔ Space P x') := fun h h' =>
    agree_goeritz (fun n hn => h n (tR n hn)) (fun n hn => h' n (tR n hn)) hA
  have F0 : ∀ (r u : Rat) (y : Vec), Space Z y → Space Z (fun n => r + u * y n) := fun r u y hy => by
    have := space_closed Z _ u _ (space_const Z r) hy; exact this
  have F1 : ∀ (r u : Rat) (x y : Vec), goeritz Z (fun n => r + u * x n) y = u * goeritz Z x y := fun r u x y => by
    have := (form Z).lin (fun _ => r) u x y
    show goeritz Z (axpy (fun _ => r) u x) y = _
    rw [show goeritz Z (axpy (fun _ => r) u x) y = goeritz Z (fun _ => r) y + u * goeritz Z x y from this, goeritz_const]; grind
  have F1' : ∀ (r u : Rat) (x y : Vec), goeritz Z x (fun n => r + u * y n) = u * goeritz Z x y := fun r u x y => by
    have h1 : goeritz Z x (fun n => r + u * y n) = goeritz Z (fun n => r + u * y n) x := (form Z).symm _ _
    have h2 : goeritz Z y x = goeritz Z x y := (form Z).symm _ _
    rw [h1, F1, h2]
  have hN0 : N ≤ 0 := by have : (0 : Rat) ≤ j := Rat.natCast_nonneg; grind
  -- continuing numberings
  have inN : ∀ w, w T.l = w T.r → w T.h = w T.t →
      (fun n => into T M z w (T.name M n)) = fun n => w T.h + (w T.l - w T.h) * z n := fun w h1 h2 => by
    funext n
    simp only [Temp.name]
    split
    · next hn =>
      rcases ends n hn with rfl | rfl | rfl | rfl <;> simp only [Temp.end', into]
      · rw [if_pos tl, z0]; grind
      · rw [if_pos th, z1]; grind
      · rw [if_pos tr, z2]; grind
      · rw [if_pos tt, z3]; grind
    · simp only [into]; rw [if_neg (by omega), show M + n - M = n by omega]
  have outN : ∀ y, y 0 = y 2 → (fun n => beyond M y (T.name M n)) = fun n => y (ν n) := fun y h => by
    funext n
    simp only [Temp.name, ν]
    split
    · next hn =>
      rcases ends n hn with rfl | rfl | rfl | rfl <;> simp only [Temp.end', beyond]
      · rw [if_pos tl]
      · rw [if_pos th]
      · rw [if_pos tr, h]
      · rw [if_pos tt, h]
    · simp only [beyond]; rw [if_neg (by omega)]; congr 1; omega
  have wiN : ∀ x : Vec, x T.l = x T.r → x T.h = x T.t →
      (fun n => within T M z x (ν n)) = fun n => x (T.name M n) - (x T.l - x T.h) * z n := fun x h1 h2 => by
    funext n
    simp only [Temp.name, ν]
    split
    · next hn =>
      rcases ends n hn with rfl | rfl | rfl | rfl <;> simp only [Temp.end', within]
      · rw [if_pos (by omega), z0]; grind
      · rw [if_pos (by omega), z1]; grind
      · rw [if_pos (by omega), z2]; grind
      · rw [if_pos (by omega), z3]; grind
    · simp only [within]; rw [if_neg (by omega), show 3 + n - 3 = n by omega]
  have lo : ∀ x, Space P x → x T.l = x T.r := fun x hx => level_path hx l1 l2 l3
  have hi : ∀ x, Space P x → x T.h = x T.t := fun x hx => level_path hx u1 u2 u3
  -- the tie has signature 0
  obtain ⟨a, b, ha, hb, _, _⟩ := exists_signature_ge (paint (tie X) L'.bits) (p₀ := 0) (q₀ := 0) trivial trivial
  have hab := signature_bound hL' (s := a - b - total (·.corr) (paint (tie X) L'.bits))
    ⟨a, b, ha, hb, by omega⟩ h0
  rw [cW] at hab
  -- enough positive directions
  have p0 : Pos (Space (P ++ T.bars j)) (form (P ++ T.bars j)) vs.length :=
    pos_of_independent (F := form _) (e := 1) (fun v w => by
      show goeritz _ _ _ = _; rw [goeritz_vec, Int.one_mul]) vs h2 fun _ _ h => h
  have good : ∀ w, Space P w → Space (paint (T.plug M X) L.bits) (into T M z w) ∧
      ∀ y, goeritz (paint (T.plug M X) L.bits) (into T M z w) y =
        goeritz P w y + (w T.l - w T.h) * goeritz Z z (fun n => y (T.name M n)) := fun w hw => by
    have far : ∀ n < M, into T M z w n = w n := fun n hn => by simp only [into]; rw [if_pos hn]
    refine ⟨(sV _).mpr ⟨(agP (y := w) (y' := w) far fun _ _ => rfl).2.mpr hw, ?_⟩, fun y => ?_⟩
    · rw [inN w (lo w hw) (hi w hw)]; exact F0 _ _ _ hz
    · rw [gV, inN w (lo w hw) (hi w hw), F1, (agP far fun _ _ => rfl).1]
  have p1 : Pos (Space (paint (T.plug M X) L.bits)) (form (paint (T.plug M X) L.bits)) (vs.length + a) := by
    refine Pos.sum (U := Space P) (f := into T M z) (g := beyond M) (space_closed _) (space_closed _) (beyond_linear M) ha.1
      (into_linear T M z) (space_closed _) (fun w hw => (good w hw).1) (fun y hy => ?_) (fun w hw y hy => ?_) ?_
    · have hy' := (sW y).mp hy
      have h02 : y 0 = y 2 := (hlev _ hy').1
      have far : ∀ n < M, beyond M y n = y 0 := fun n hn => by simp only [beyond]; rw [if_pos hn]
      refine ⟨(sV _).mpr ⟨(agP (y := y) (y' := y) far fun _ _ => rfl).2.mpr (space_const _ _), by rw [outN y h02]; exact hy'⟩, ?_⟩
      show goeritz _ _ _ ≤ goeritz _ _ _
      rw [gV, gW, outN y h02, (agP far far).1, goeritz_const]; grind
    · have hy' := (sW y).mp hy
      have h02 : y 0 = y 2 := (hlev _ hy').1
      have far : ∀ n < M, beyond M y n = y 0 := fun n hn => by simp only [beyond]; rw [if_pos hn]
      show goeritz _ _ _ = 0
      have h5 : goeritz P w (fun _ => y 0) = 0 := ((form P).symm _ _).trans (goeritz_const P _ w)
      rw [(good w hw).2, outN y h02, (agP (fun _ _ => rfl) far).1, h5, hharm _ hy' rfl]; grind
    · refine Pos.congr (space_closed _) (space_closed _) (fun w hw' => ?_) p0
      have hw := (space_append.mp hw').1
      refine ⟨hw, ?_⟩
      show goeritz (P ++ T.bars j) w w ≤ goeritz _ _ _
      have far : ∀ n < M, into T M z w n = w n := fun n hn => by simp only [into]; rw [if_pos hn]
      rw [(good w hw).2, inN w (lo w hw) (hi w hw), F1', (agP (fun _ _ => rfl) far).1, hzz,
        goeritz_append, bars_form T w (hi w hw)]
      have := Rat.mul_nonneg (square_nonneg (w T.l - w T.h)) (b := -N - j) (by grind)
      grind
  -- few negative ones
  obtain ⟨p, q, hp, hq, h5, _⟩ := exists_signature_ge (paint (T.plug M X) L.bits) p1 (q₀ := 0) trivial
  have q1 : q ≤ b + ks.length := by
    refine Classical.byContradiction fun hlt => ?_
    have hq' := Pos.conditions ks (k := q - ks.length) (space_closed _) (by
      rw [show q - ks.length + ks.length = q by omega]; exact hq.1)
    have := hb.2 (q - ks.length) (Pos.mono _ (f := within T M z) ((space_closed _).conditions ks) (space_closed _)
      (within_linear T M z) (fun x hx => ?_) (fun x hx => ?_) hq')
    · omega
    · obtain ⟨x1, x2⟩ := (sV x).mp hx.1
      rw [sW, wiN x (lo x x1) (hi x x1)]
      have := space_closed Z _ (-(x T.l - x T.h)) _ x2 hz
      refine (space_agree fun C _ => ?_).mpr this
      simp only [axpy]; grind
    · obtain ⟨x1, x2⟩ := (sV x).mp hx.1
      show -goeritz _ x x ≤ -goeritz _ _ _
      rw [gV, gW, wiN x (lo x x1) (hi x x1)]
      let u := x T.l - x T.h
      let v : Vec := fun n => x (T.name M n) - u * z n
      have ev : (fun n => x (T.name M n)) = axpy v u z := by funext n; simp only [axpy, v]; grind
      have hv : Space Z v := by
        have := space_closed Z _ (-u) _ x2 hz
        refine (space_agree fun C _ => ?_).mpr this
        simp only [axpy, v]; grind
      have hv01 : v 0 = v 1 := by
        show x T.l - u * z 0 = x T.h - u * z 1
        rw [z0, z1]; grind
      have h6 : goeritz Z v z = 0 := ((form Z).symm _ _).trans (hharm v hv hv01)
      have h7 : goeritz Z (axpy v u z) (axpy v u z) = goeritz Z v v + 2 * u * goeritz Z v z + u * u * goeritz Z z z :=
        (form Z).sq v u z
      have h8 := goeritz_nonneg (e := 1) rfl x P (held_spec h1 x1 hx.2)
      simp only [Rat.intCast_one, Rat.one_mul] at h8
      rw [ev, h7, h6, hzz]
      show _ ≤ -goeritz Z v v
      have := Rat.mul_nonneg (square_nonneg u) (b := -N) (by grind)
      grind
  have := signature_bound hL (s := p - q - total (·.corr) (paint (T.plug M X) L.bits)) ⟨p, q, hp, hq, by omega⟩ hn
  rw [cV] at this
  replace h3 : 2 * (m : Int) - 1 ≤ vs.length - ks.length - total (·.corr) P := h3
  omega

end KnotCert
