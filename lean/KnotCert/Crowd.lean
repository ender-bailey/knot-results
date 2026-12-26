import KnotCert.Room
import KnotCert.Lowers
import KnotCert.Families

/-!
# Three changes are needed, for a whole row, from one published theorem

`OwensDonaldson` states a consequence of two theorems that are not proved here: Owens' refinement of Montesinos' trick and
Donaldson's theorem on definite 4-manifolds. `Temp.needs_three` shows with it that a knot with a row of crossings needs
three changes, for every row that is long enough. Everything apart from `OwensDonaldson` is proved.
-/

namespace KnotCert

/-- An integer on every edge. -/
def whole (v : Nat → Int) : Vec := fun n => (v n : Int)

/-- **Not proved here.** If the signature says that `d` needs at least `m` changes, `m` changes are enough, and the
Goeritz form of one colouring is definite with the sign `e` opposite to the signature, then the form embeds in a standard
lattice next to `2 m` more vectors `x i` and `f i`. The rank `N` is the rank of the form plus `2 m`. By the formula of
Gordon and Litherland that is `e` times the correction term.

Why it is true: the double branched cover of `d` bounds a definite 4-manifold with the Goeritz form (Gordon and
Litherland, Invent. Math. 47, 1978), and with the other orientation one of rank `2 m` whose form has the basis `x i`, `f i`
(Owens, arXiv:math/0506485, Theorem 3 and Lemma 2.2, with `p = 0` and `n = m`). Together they form a closed definite 4-manifold,
whose form is diagonal by Donaldson's theorem (J. Differential Geom. 26, 1987). -/
def OwensDonaldson : Prop :=
  ∀ (d : Diagram) (L : Layout) (m : Nat) (e : Int), e = 1 ∨ e = -1 → L.fits d = true → Unknots d m →
    Signature (paint d L.bits) (-2 * m * e) → (∀ x, Space (paint d L.bits) x → 0 ≤ (e : Rat) * goeritz (paint d L.bits) x x) →
    ∃ (N : Nat) (φ : (Nat → Int) → Nat → Int) (x f : Nat → Nat → Int), (N : Int) = e * total (·.corr) (paint d L.bits) ∧
      (∀ v w, Space (paint d L.bits) (whole v) → Space (paint d L.bits) (whole w) →
        ((dot N (φ v) (φ w) : Int) : Rat) = e * goeritz (paint d L.bits) (whole v) (whole w)) ∧
      (∀ v, Space (paint d L.bits) (whole v) → ∀ i < m, dot N (φ v) (x i) = 0 ∧ dot N (φ v) (f i) = 0) ∧
      ∀ i < m, ∀ j < m, dot N (x i) (x j) = (if i = j then 2 else 0) ∧ dot N (x i) (f j) = if i = j then 1 else 0

/-! ## Integer vectors -/

def gz : List Coloured → (Nat → Int) → (Nat → Int) → Int
  | [], _, _ => 0
  | C :: R, v, w => C.sign * ((v C.a - v C.c) * (w C.a - w C.c)) + gz R v w

theorem goeritz_whole (A : List Coloured) (v w : Nat → Int) : goeritz A (whole v) (whole w) = (gz A v w : Int) := by
  induction A with
  | nil => rfl
  | cons C R ih =>
    simp only [goeritz, gz, ih, Coloured.term, whole, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_sub]

theorem gz_append (A B : List Coloured) (v w : Nat → Int) : gz (A ++ B) v w = gz A v w + gz B v w := by
  induction A with
  | nil => simp [gz]
  | cons C A ih => simp only [List.cons_append, gz, ih]; omega

theorem gz_list (A : List Coloured) (v w : List Int) : gz A (v.getD · 0) (w.getD · 0) = intForm A v w := by
  induction A with
  | nil => rfl
  | cons C A ih => simp only [gz, intForm, ih]

theorem gz_far {A : List Coloured} {v w : Nat → Int} (h : ∀ C ∈ A, w C.a = 0 ∧ w C.c = 0) : gz A v w = 0 := by
  induction A with
  | nil => rfl
  | cons C A ih =>
    obtain ⟨h1, h2⟩ := h C (by simp)
    simp only [gz, ih fun C hC => h C (by simp [hC]), h1, h2]; simp

/-! ## A row that is coloured along its length -/

/-- The colour that puts a white region between any two crossings of the row, and a correction for each crossing. -/
def Lengthwise (u : Bool) (b : Bool × Bool × Bool) : Prop := b.1 = !u ∧ (b.2.1 == b.2.2) = u

/-- An edge of each region along the row: region 0 is left of it, and the last one right of it. -/
def place (l r : Nat) (ls : List Pair) (i : Nat) : Nat :=
  if i = 0 then l else if i ≤ ls.length then (ls.getD (i - 1) (0, 0)).1 else r

theorem place_succ (l r : Nat) (q : Pair) (ls : List Pair) (i : Nat) : place l r (q :: ls) (i + 1) = place q.1 r ls i := by
  match i with
  | 0 => simp [place]
  | i + 1 => simp [place]

theorem upto_front (f : Nat → Int) : ∀ n : Nat, upto (n + 1) f = f 0 + upto n fun i => f (i + 1)
  | 0 => by simp [upto]
  | n + 1 => by rw [upto, upto_front f n, upto]; omega

/-- The sign that the squares of such a row have. -/
def rowSign (u : Bool) : Int := if u then -1 else 1

theorem long_space {u : Bool} {x : Vec} {r t : Nat} : ∀ {ls : List Pair} {l h : Nat} {bs : Bits},
    bs.length = ls.length + 1 → (∀ b ∈ bs, Lengthwise u b) →
    (Space (paint (row u l h r t ls) bs) x ↔ x l = x h ∧ x r = x t ∧ ∀ p ∈ ls, x p.1 = x p.2)
  | [], l, h, [(w, o, p)], _, hb => by
    have : w = !u := (hb (w, o, p) (by simp)).1
    subst this
    cases u <;> simp [row, col, paint, Space, Coloured.Flat] <;> grind
  | [], _, _, [], hl, _ => by simp at hl
  | [], _, _, _ :: _ :: _, hl, _ => by simp at hl
  | _ :: _, _, _, [], hl, _ => by simp at hl
  | (a, b) :: ls, l, h, (w, o, p) :: bs, hl, hb => by
    have : w = !u := (hb (w, o, p) (by simp)).1
    subst this
    have ih := long_space (x := x) (r := r) (t := t) (ls := ls) (l := a) (h := b) (bs := bs) (by simpa using hl)
      fun b hb' => hb b (by simp [hb'])
    have e : Space (paint (row u l h r t ((a, b) :: ls)) ((!u, o, p) :: bs)) x ↔
        (x a = x b ∧ x h = x l) ∧ Space (paint (row u a b r t ls) bs) x := by
      cases u <;> simp [row, col, paint, Space, Coloured.Flat]
    rw [e, ih]
    simp only [List.mem_cons, forall_eq_or_imp]
    grind

theorem long_form {u : Bool} {v w : Nat → Int} {r t : Nat} (hv : v r = v t) (hw : w r = w t) : ∀ {ls : List Pair} {l h : Nat} {bs : Bits},
    bs.length = ls.length + 1 → (∀ b ∈ bs, Lengthwise u b) → v l = v h → w l = w h →
    (∀ p ∈ ls, v p.1 = v p.2 ∧ w p.1 = w p.2) →
    gz (paint (row u l h r t ls) bs) v w = rowSign u * upto (ls.length + 1) fun i =>
      (v (place l r ls i) - v (place l r ls (i + 1))) * (w (place l r ls i) - w (place l r ls (i + 1)))
  | [], l, h, [(b, o, p)], _, hb, h1, h2, _ => by
    have : b = !u := (hb (b, o, p) (by simp)).1
    subst this
    cases u <;> simp [row, col, paint, gz, Coloured.sign, rowSign, upto, place, h1, h2, hv, hw] <;> grind
  | [], _, _, [], hl, _, _, _, _ => by simp at hl
  | [], _, _, _ :: _ :: _, hl, _, _, _, _ => by simp at hl
  | _ :: _, _, _, [], hl, _, _, _, _ => by simp at hl
  | (a, b) :: ls, l, h, (c, o, p) :: bs, hl, hb, h1, h2, h3 => by
    have : c = !u := (hb (c, o, p) (by simp)).1
    subst this
    simp only [List.mem_cons, forall_eq_or_imp] at h3
    obtain ⟨⟨h4, h5⟩, h6⟩ := h3
    have ih := long_form hv hw (ls := ls) (l := a) (h := b) (bs := bs) (by simpa using hl)
      (fun b hb' => hb b (by simp [hb'])) h4 h5 h6
    have e : gz (paint (row u l h r t ((a, b) :: ls)) ((!u, o, p) :: bs)) v w =
        rowSign u * ((v l - v a) * (w l - w a)) + gz (paint (row u a b r t ls) bs) v w := by
      cases u <;> simp [row, col, paint, gz, Coloured.sign, rowSign, h1, h2, h4, h5] <;> grind
    rw [e, ih, ← Int.mul_add, List.length_cons, upto_front _ (ls.length + 1)]
    simp only [place_succ]
    rfl

theorem long_corr {u : Bool} {r t : Nat} : ∀ {ls : List Pair} {l h : Nat} {bs : Bits}, bs.length = ls.length + 1 →
    (∀ b ∈ bs, Lengthwise u b) → total (·.corr) (paint (row u l h r t ls) bs) = rowSign u * (ls.length + 1 : Nat)
  | [], _, _, [], hl, _ => by simp at hl
  | _ :: _, _, _, [], hl, _ => by simp at hl
  | [], _, _, _ :: _ :: _, hl, _ => by simp at hl
  | [], l, h, [(w, o, p)], _, hb => by
    obtain ⟨h1, h2⟩ := hb _ (List.mem_cons_self ..)
    simp only at h1 h2; subst h1
    cases u <;> simp [row, col, paint, total, Coloured.corr, Coloured.sign, rowSign] <;>
      cases o <;> cases p <;> simp_all
  | (a, b) :: ls, l, h, (w, o, p) :: bs, hl, hb => by
    obtain ⟨h1, h2⟩ := hb _ (List.mem_cons_self ..)
    simp only at h1 h2; subst h1
    have ih := long_corr (r := r) (t := t) (ls := ls) (l := a) (h := b) (bs := bs) (by simpa using hl) fun b hb' => hb b (by simp [hb'])
    have e : total (·.corr) (paint (row u l h r t ((a, b) :: ls)) ((!u, o, p) :: bs)) =
        rowSign u + total (·.corr) (paint (row u a b r t ls) bs) := by
      cases u <;> simp [row, col, paint, total, Coloured.corr, Coloured.sign, rowSign] <;>
      cases o <;> cases p <;> simp_all
    rw [e, ih, List.length_cons]
    cases u <;> simp [rowSign] <;> omega

theorem long_sign {u : Bool} {r t : Nat} : ∀ {ls : List Pair} {l h : Nat} {bs : Bits},
    (∀ b ∈ bs, Lengthwise u b) → ∀ C ∈ paint (row u l h r t ls) bs, C.sign = rowSign u
  | [], _, _, [], _, C, hC => by cases u <;> simp [row, col, paint] at hC
  | (_, _) :: _, _, _, [], _, C, hC => by cases u <;> simp [row, col, paint] at hC
  | [], l, h, (w, o, p) :: bs, hb, C, hC => by
    obtain ⟨h1, _⟩ := hb _ (List.mem_cons_self ..)
    simp only at h1; subst h1
    cases u <;> cases bs <;> simp [row, col, paint] at hC <;> subst hC <;> rfl
  | (a, b) :: ls, l, h, (w, o, p) :: bs, hb, C, hC => by
    obtain ⟨h1, _⟩ := hb _ (List.mem_cons_self ..)
    simp only at h1; subst h1
    have ih := long_sign (r := r) (t := t) (ls := ls) (l := a) (h := b) (bs := bs) (fun b hb' => hb b (by simp [hb'])) C
    cases u <;> simp only [row, col, paint, List.mem_cons] at hC <;> rcases hC with rfl | hC <;> first | rfl | exact ih hC

/-! ## Products along a row -/

def spot (a : Nat) : Nat → Int := fun i => if i = a then 1 else 0

theorem lap {f : Nat → Int} {a : Nat} : ∀ {n : Nat}, a + 1 < n →
    (upto n fun i => (f i - f (i + 1)) * (spot (a + 1) i - spot (a + 1) (i + 1))) = 2 * f (a + 1) - f a - f (a + 2)
  | 0, h => by omega
  | n + 1, h => by
    have low : ∀ m ≤ a, (upto m fun i => (f i - f (i + 1)) * (spot (a + 1) i - spot (a + 1) (i + 1))) = 0 := fun m hm => by
      rw [upto_congr (g := fun _ => 0) fun i hi => by simp only [spot]; rw [if_neg (by omega), if_neg (by omega)]; simp, upto_zero]
    by_cases e : n = a + 1
    · subst e
      rw [upto, upto, low a (Nat.le_refl _)]; simp [spot]; grind
    · rw [upto, lap (n := n) (by omega)]; simp only [spot]; rw [if_neg (by omega), if_neg (by omega)]; simp

theorem lap_end {f : Nat → Int} (n : Nat) (s : Int) :
    (upto (n + 1) fun i => (f i - f (i + 1)) * (s * spot (n + 1) i - s * spot (n + 1) (i + 1))) = s * (f (n + 1) - f n) := by
  rw [upto, upto_congr (g := fun _ => 0) fun i hi => by simp only [spot]; rw [if_neg (by omega), if_neg (by omega)]; simp, upto_zero]
  simp [spot]; grind

/-! ## The knot -/

/-- One of the vectors that are left when the row is gone: a numbering of the white regions outside, or `x j`. -/
inductive OuterRow
  | region (v : List Int)
  | extra (j : Nat)

/-- Their products, without the row. -/
def OuterRow.with (A : List Coloured) (e : Int) : OuterRow → OuterRow → Int
  | .region v, .region w => e * intForm A v w
  | .extra i, .extra j => if i = j then 2 else 0
  | _, _ => 0

def products (A : List Coloured) (e : Int) (rows : List OuterRow) : List (List Int) :=
  (List.range rows.length).map fun i => (List.range (rows.length - i)).map fun j =>
    (rows.getD i (.extra 0)).with A e (rows.getD (i + j) (.extra 0))

/-- No coordinate of both `x 0` and `x 1`. They are vectors number `a` and `b`. -/
def clash (a b : Nat) (c : List Int) : Bool := decide (c.getD a 0 * c.getD b 0 ≠ 0)

/-- The shortest row that is checked: of 3 crossings if `three`, else of 2. The colours of longer rows follow from it. -/
def short (M : Nat) (three : Bool) : List Pair := if three then [(M, M + 1), (M + 2, M + 3)] else [(M, M + 1)]

/-- What has to be checked for one template and one parity of the row. `rows` are vectors as above. Number `p` is joined to the row, and `a` and `b` are
`x 0` and `x 1`. `ks` and `paths` bound the rank as in `held`, `B` bounds the squares, and `G` lists the products. -/
def Temp.crowded (T : Temp) (u three : Bool) (M : Nat) (L : Layout) (rows : List OuterRow) (p a b : Nat) (ks : List (Nat × Nat))
    (paths : List (List Nat)) (B : Nat) (G : List (List Int)) : Bool :=
  let A := paint T.rest (L.bits.take T.rest.length)
  let e := rowSign u
  quick (T.fill u (short M three)) L && T.below M &&
  (L.bits.drop T.rest.length).all (fun b => b.1 == !u && (b.2.1 == b.2.2) == u) &&
  A.all (fun C => C.sign == e) && held (-e) (ks ++ [(T.l, T.r)]) paths A && ks.all (fun k => k.1 < M && k.2 < M) &&
  decide (e * total (·.corr) A = ks.length + 4) &&
  (List.range rows.length).all (fun i => match rows.getD i (.extra 0) with
    | .region v => A.all (flatOn v) && v.length ≤ M && v.getD T.l 0 == 0 && v.getD T.h 0 == 0 &&
        v.getD T.r 0 == (if i = p then 1 else 0) && v.getD T.t 0 == (if i = p then 1 else 0) &&
        decide (e * intForm A v v + (if i = p then 2 else 0) ≤ B)
    | .extra j => decide (j < 2 ∧ i ≠ p)) &&
  decide (p < rows.length ∧ a < rows.length ∧ b < rows.length ∧ 5 ≤ B) &&
  (match rows.getD a (.extra 2), rows.getD b (.extra 2) with
    | .extra 0, .extra 1 => true
    | _, _ => false) &&
  decide (products A e rows = G) && run 200 (ks.length + 4) (clash a b) G

theorem tot_append (f : Col → Int) : ∀ A B : List Col, tot (A ++ B) f = tot A f + tot B f
  | [], _ => by simp [tot]
  | _ :: A, B => by simp only [List.cons_append, tot, tot_append f A B]; omega

theorem tot_range (c : Nat → Col) (f : Col → Int) : ∀ m : Nat, tot ((List.range m).map c) f = upto m fun q => f (c q)
  | 0 => rfl
  | m + 1 => by rw [List.range_succ, List.map_append, tot_append, tot_range c f m, upto]; simp [tot]

theorem row_of {cs : List Col} {i : Nat} {g : Nat → Int} : ∀ {n o : Nat}, (∀ j < n, g j = tot cs fun c => c i * c (o + j)) →
    RowIs (· i) cs o ((List.range n).map g)
  | 0, _, _ => trivial
  | n + 1, o, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    exact ⟨h 0 (by omega), row_of fun j hj => by
      have := h (j + 1) (by omega); rw [show o + (j + 1) = o + 1 + j by omega] at this; exact this⟩

theorem gram_of {cs : List Col} {g : Nat → Nat → Int} : ∀ {n o : Nat}, (∀ i j, i + j < n → g i j = tot cs fun c => c (o + i) * c (o + (i + j))) →
    Gram cs o ((List.range n).map fun i => (List.range (n - i)).map (g i))
  | 0, _, _ => trivial
  | n + 1, o, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨by simp, row_of fun j hj => ?_, ?_⟩
    · have := h 0 j (by omega); simpa using this
    · have := gram_of (cs := cs) (g := fun i j => g (i + 1) j) (n := n) (o := o + 1) fun i j hij => by
        have := h (i + 1) j (by omega)
        rw [show o + (i + 1) = o + 1 + i by omega, show o + (i + 1 + j) = o + 1 + (i + j) by omega] at this; exact this
      simpa [Function.comp_def, Nat.succ_eq_add_one, Nat.add_sub_add_right] using this

theorem seg_getD (c : Col) : ∀ {n o i : Nat}, i < n → (seg c o n).getD i 0 = c (o + i)
  | 0, _, _, h => by omega
  | n + 1, o, 0, _ => rfl
  | n + 1, o, i + 1, h => by
    have := seg_getD c (n := n) (o := o + 1) (i := i) (by omega)
    simp only [seg, List.getD_cons_succ, this]; congr 1; omega

/-- Two orthogonal vectors of square 2 share no coordinate, if some vector has products 1 and 0 with them. -/
theorem roots_apart {N : Nat} {x y f : Nat → Int} (hx : dot N x x = 2) (hy : dot N y y = 2) (h : dot N x y = 0)
    (h1 : dot N x f = 1) (h0 : dot N y f = 0) {q : Nat} (hq : q < N) : x q * y q = 0 := by
  by_cases e1 : x q = 0
  · rw [e1, Int.zero_mul]
  by_cases e2 : y q = 0
  · rw [e2, Int.mul_zero]
  obtain ⟨b, r⟩ := root_at hx hq e1
  obtain ⟨b', r'⟩ := root_at hy hq e2
  have h3 := r.even h
  have : b = b' := Classical.byContradiction fun hn => by
    have := r'.far b r.hb r.ne.symm hn; omega
  subst this
  rw [r.dot] at h1; rw [r'.dot] at h0
  rcases r.va with e | e <;> rcases r.vb with e' | e' <;> rcases r'.va with e3 | e3 <;> rcases r'.vb with e4 | e4 <;>
    rw [e, e'] at h1 <;> rw [e3, e4] at h0 <;> omega

/-- The edges of region `i + 1` along the row. -/
def inrow (ls : List Pair) (i : Nat) : Nat → Int := fun n =>
  if n = (ls.getD i (0, 0)).1 ∨ n = (ls.getD i (0, 0)).2 then 1 else 0

theorem getD_mem {ls : List Pair} {i : Nat} (h : i < ls.length) : ls.getD i (0, 0) ∈ ls := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

theorem flat_mem {ls : List Pair} {q : Pair} (h : q ∈ ls) : q.1 ∈ flat ls ∧ q.2 ∈ flat ls :=
  ⟨List.mem_flatMap.mpr ⟨q, h, by simp⟩, List.mem_flatMap.mpr ⟨q, h, by simp⟩⟩

theorem flat_apart : ∀ {ls : List Pair}, (flat ls).Nodup → ∀ {i j : Nat}, i < ls.length → j < ls.length → i ≠ j →
    (ls.getD i (0, 0)).1 ≠ (ls.getD j (0, 0)).1 ∧ (ls.getD i (0, 0)).1 ≠ (ls.getD j (0, 0)).2 ∧
    (ls.getD i (0, 0)).2 ≠ (ls.getD j (0, 0)).2
  | [], _, _, _, h, _, _ => by simp at h
  | q :: ls, hn, i, j, hi, hj, hne => by
    rw [flat_cons] at hn
    obtain ⟨h2, h3⟩ := List.nodup_cons.mp hn
    obtain ⟨h4, h5⟩ := List.nodup_cons.mp h3
    match i, j with
    | 0, 0 => exact absurd rfl hne
    | 0, j + 1 =>
      have := flat_mem (getD_mem (ls := ls) (i := j) (by simpa using hj))
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨fun e => h2 (by rw [e]; exact List.mem_cons_of_mem _ this.1), fun e => h2 (by rw [e]; exact List.mem_cons_of_mem _ this.2), fun e => h4 (by rw [e]; exact this.2)⟩
    | i + 1, 0 =>
      have := flat_mem (getD_mem (ls := ls) (i := i) (by simpa using hi))
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨fun e => h2 (by rw [← e]; exact List.mem_cons_of_mem _ this.1), fun e => h4 (by rw [← e]; exact this.1), fun e => h4 (by rw [← e]; exact this.2)⟩
    | i + 1, j + 1 =>
      simp only [List.getD_cons_succ]
      exact flat_apart h5 (by simpa using hi) (by simpa using hj) (by omega)

theorem next_lengthwise {u : Bool} {b : Bool × Bool × Bool} (h : Lengthwise u b) : Lengthwise u (nextBits u b) := by
  obtain ⟨w, o, q⟩ := b
  revert h; cases u <;> cases w <;> cases o <;> cases q <;> simp [Lengthwise, nextBits]

theorem paint_mem : ∀ {d : Diagram} {bits : Bits}, ∀ C ∈ paint d bits, C.a ∈ labels d ∧ C.c ∈ labels d
  | [], _, C, hC => by simp [paint] at hC
  | _ :: _, [], C, hC => by simp [paint] at hC
  | (a, b, c, e) :: d, (w, o, p) :: bits, C, hC => by
    simp only [paint, List.mem_cons] at hC
    simp only [labels_cons, List.mem_cons]
    rcases hC with rfl | hC
    · simp
    · have := paint_mem C hC; simp [this]

theorem flat_zero {x : Vec} : ∀ {A : List Coloured}, (∀ C ∈ A, x C.a = x C.c) → goeritz A x x = 0
  | [], _ => rfl
  | C :: A, h => by
    simp only [goeritz, Coloured.term, flat_zero (A := A) fun C hC => h C (by simp [hC]), h C (by simp)]; grind

/-- The conditions that make the squares of the row vanish. -/
def alongs (T : Temp) (ls : List Pair) : List (Nat × Nat) :=
  (List.range (ls.length + 1)).map fun i => (place T.l T.r ls i, place T.l T.r ls (i + 1))

/-- With these conditions and those in `ks`, all squares vanish. -/
theorem rank_zero {T : Temp} {u : Bool} {P : List Coloured} {bs : Bits} {ls : List Pair} {ks : List (Nat × Nat)}
    {paths : List (List Nat)} (hP : ∀ C ∈ P, C.sign = rowSign u) (h5 : held (-rowSign u) (ks ++ [(T.l, T.r)]) paths P = true)
    (l1 : bs.length = ls.length + 1) (hb : ∀ b ∈ bs, Lengthwise u b) {x : Vec}
    (hx : Space (P ++ paint (row u T.l T.h T.r T.t ls) bs) x) (hk : ∀ k ∈ alongs T ls ++ ks, x k.1 = x k.2) :
    goeritz (P ++ paint (row u T.l T.h T.r T.t ls) bs) x x = 0 := by
  obtain ⟨hx1, hx2⟩ := space_append.mp hx
  have hstep : ∀ i < ls.length + 1, x (place T.l T.r ls i) = x (place T.l T.r ls (i + 1)) := fun i hi =>
    hk _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  have hall : ∀ i ≤ ls.length + 1, x (place T.l T.r ls i) = x T.l := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [← hstep i (by omega)]; exact ih (by omega)
  have hlr : x T.l = x T.r := by
    have := hall (ls.length + 1) (Nat.le_refl _)
    simp only [place] at this; rw [if_neg (by omega), if_neg (by omega)] at this; exact this.symm
  obtain ⟨q1, q2, q3⟩ := (long_space l1 hb).mp hx2
  have hin : ∀ q ∈ ls, x q.1 = x T.l := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have := hall (i + 1) (by omega)
    simp only [place] at this
    rw [if_neg (by omega), if_pos (by omega)] at this
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this
  refine flat_zero fun C hC => ?_
  rcases List.mem_append.mp hC with hC | hC
  · rcases held_spec h5 hx1 (fun k hk' => by
      rcases List.mem_append.mp hk' with h | h
      · exact hk k (List.mem_append_right _ h)
      · simp only [List.mem_singleton] at h; subst h; exact hlr) C hC with h | h
    · have := hP C hC; have : rowSign u = 1 ∨ rowSign u = -1 := by cases u <;> simp [rowSign]
      omega
    · exact h
  · have hlab : ∀ y ∈ labels (row u T.l T.h T.r T.t ls), x y = x T.l := fun y hy => by
      rcases mem_row.mp hy with h | h | h | h | h
      · rw [h]
      · rw [h, q1]
      · rw [h, hlr]
      · rw [h, ← q2, hlr]
      · obtain ⟨q, hq, h⟩ := List.mem_flatMap.mp h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hin q hq
        · rw [← q3 q hq]; exact hin q hq
    obtain ⟨m1, m2⟩ := paint_mem C hC
    rw [hlab _ m1, hlab _ m2]

/-- So if two changes are enough, the signature is known. -/
theorem signature_known {A : List Coloured} {d : Diagram} {L : Layout} (hL : L.fits d = true) (hA : paint d L.bits = A) {e : Int}
    (he : e = 1 ∨ e = -1) (hs : ∀ C ∈ A, C.sign = e) {ks : List (Nat × Nat)}
    (hk : ∀ x, Space A x → (∀ k ∈ ks, x k.1 = x k.2) → goeritz A x x = 0) (hc : e * total (·.corr) A = ks.length + 4)
    (hn : Unknots d 2) : Signature A (-2 * (2 : Nat) * e) ∧ ∀ x, 0 ≤ (e : Rat) * goeritz A x x := by
  have hdef : ∀ x, 0 ≤ (e : Rat) * goeritz A x x := fun x =>
    goeritz_nonneg (by rcases he with rfl | rfl <;> rfl) x _ fun C hC => .inl (hs C hC)
  refine ⟨?_, hdef⟩
  obtain ⟨p, q, hp, hq, _, _⟩ := exists_signature_ge A (p₀ := 0) (q₀ := 0) trivial trivial
  have hb := signature_bound hL (s := p - q - total (·.corr) A) (by rw [hA]; exact ⟨p, q, hp, hq, by omega⟩) hn
  have p1 := pos_le_conditions ks (space_closed _) (fun x hx h => by
    show goeritz _ _ _ ≤ 0; rw [hk x hx h]; exact Rat.le_refl) hp.1
  have q1 := pos_le_conditions ks (space_closed _) (fun x hx h => by
    show -goeritz _ _ _ ≤ 0; rw [hk x hx h]; decide) hq.1
  rcases he with rfl | rfl
  · have q0 := pos_le_conditions (F := (form A).neg) [] (space_closed _) (fun x _ _ => by
      show -goeritz _ _ _ ≤ 0; have := hdef x; simp at this; grind) hq.1
    simp at q0
    exact ⟨p, q, hp, hq, by omega⟩
  · have p0 := pos_le_conditions (F := form A) [] (space_closed _) (fun x _ _ => by
      show goeritz _ _ _ ≤ 0; have := hdef x; simp at this; grind) hp.1
    simp at p0
    exact ⟨p, q, hp, hq, by omega⟩

/-! ### Products of the vectors along the row and outside -/

section
variable {T : Temp} {u : Bool} {M : Nat} {P : List Coloured} {bs : Bits} {ls : List Pair}

theorem inrow_place (hls : NewPairs M ls) (hl : T.l < M) (hr : T.r < M) {i : Nat} (hi : i < ls.length) :
    ∀ j ≤ ls.length + 1, inrow ls i (place T.l T.r ls j) = spot (i + 1) j := fun j hj => by
  have hm := flat_mem (getD_mem hi)
  have h1 := hls.2 _ hm.1; have h2 := hls.2 _ hm.2
  by_cases e : j = 0
  · have : place T.l T.r ls j = T.l := if_pos e
    simp only [inrow, spot]; rw [this, if_neg (by omega), if_neg (by omega)]
  · by_cases e' : j ≤ ls.length
    · have h : place T.l T.r ls j = (ls.getD (j - 1) (0, 0)).1 := by simp only [place]; rw [if_neg e, if_pos e']
      simp only [inrow, spot]; rw [h]
      by_cases e2 : j = i + 1
      · subst e2; rw [if_pos (.inl rfl), if_pos rfl]
      · have := flat_apart hls.1 (i := j - 1) (j := i) (by omega) hi (by omega)
        rw [if_neg (by rintro (h | h); exact this.1 h; exact this.2.1 h), if_neg e2]
    · have : place T.l T.r ls j = T.r := by simp only [place]; rw [if_neg e, if_neg e']
      simp only [inrow, spot]; rw [this, if_neg (by omega), if_neg (by omega)]

theorem inrow_low (hls : NewPairs M ls) {i : Nat} (hi : i < ls.length) {n : Nat} (hn : n < M) : inrow ls i n = 0 := by
  have hm := flat_mem (getD_mem hi)
  have h1 := hls.2 _ hm.1; have h2 := hls.2 _ hm.2
  simp only [inrow]; rw [if_neg (by omega)]

theorem inrow_pair (hls : NewPairs M ls) {i : Nat} (hi : i < ls.length) : ∀ q ∈ ls, inrow ls i q.1 = inrow ls i q.2 := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  have e0 : ls[j] = ls.getD j (0, 0) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  rw [e0]; simp only [inrow]
  by_cases e : j = i
  · subst e; simp
  · have h1 := flat_apart hls.1 hj hi e
    have h2 := flat_apart hls.1 hi hj (Ne.symm e)
    rw [if_neg (by rintro (h | h); exact h1.1 h; exact h1.2.1 h), if_neg (by rintro (h | h); exact h2.2.1 h.symm; exact h1.2.2 h)]

/-- A list that numbers the regions outside, 0 left of the row and `s` right of it. -/
structure Outer (T : Temp) (M : Nat) (P : List Coloured) (v : List Int) (s : Int) : Prop where
  flat : P.all (flatOn v) = true
  len : v.length ≤ M
  l : v.getD T.l 0 = 0
  h : v.getD T.h 0 = 0
  r : v.getD T.r 0 = s
  t : v.getD T.t 0 = s

theorem Outer.far {v : List Int} {s : Int} (h : Outer T M P v s) {n : Nat} (hn : M ≤ n) : v.getD n 0 = 0 := by
  have := h.len; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show v.length ≤ n by omega)]

theorem Outer.place {v : List Int} {s : Int} (h : Outer T M P v s) (hls : NewPairs M ls) :
    ∀ j ≤ ls.length + 1, v.getD (place T.l T.r ls j) 0 = s * spot (ls.length + 1) j := fun j hj => by
  simp only [spot, KnotCert.place]
  by_cases e : j = 0
  · rw [if_pos e, if_neg (by omega), h.l]; simp
  · rw [if_neg e]
    by_cases e' : j ≤ ls.length
    · rw [if_pos e', if_neg (by omega), h.far (hls.2 _ (flat_mem (getD_mem (i := j - 1) (by omega))).1)]; simp
    · rw [if_neg e', if_pos (by omega), h.r]; simp

theorem Outer.space {v : List Int} {s : Int} (h : Outer T M P v s) (hls : NewPairs M ls) (l1 : bs.length = ls.length + 1)
    (hb : ∀ b ∈ bs, Lengthwise u b) : Space (P ++ paint (row u T.l T.h T.r T.t ls) bs) (whole (v.getD · 0)) := by
  refine space_append.mpr ⟨space_vec h.flat, (long_space l1 hb).mpr ⟨?_, ?_, fun q hq => ?_⟩⟩
  · simp only [whole, h.l, h.h]
  · simp only [whole, h.r, h.t]
  · have := flat_mem hq
    simp only [whole, h.far (hls.2 _ this.1), h.far (hls.2 _ this.2)]

variable (hls : NewPairs M ls) (hT : T.l < M ∧ T.h < M ∧ T.r < M ∧ T.t < M) (hP : ∀ C ∈ P, C.a < M ∧ C.b < M ∧ C.c < M ∧ C.d < M)
  (l1 : bs.length = ls.length + 1) (hb : ∀ b ∈ bs, Lengthwise u b)

include hls hT hP l1 hb

theorem inrow_space {i : Nat} (hi : i < ls.length) : Space (P ++ paint (row u T.l T.h T.r T.t ls) bs) (whole (inrow ls i)) := by
  obtain ⟨a1, a2, a3, a4⟩ := hT
  refine space_append.mpr ⟨fun C hC => ?_, (long_space l1 hb).mpr ⟨?_, ?_, fun q hq => ?_⟩⟩
  · obtain ⟨b1, b2, b3, b4⟩ := hP C hC
    simp only [Coloured.Flat, whole, inrow_low hls hi b1, inrow_low hls hi b2, inrow_low hls hi b3, inrow_low hls hi b4]
    simp
  · simp only [whole, inrow_low hls hi a1, inrow_low hls hi a2]
  · simp only [whole, inrow_low hls hi a3, inrow_low hls hi a4]
  · simp only [whole, inrow_pair hls hi q hq]

/-- The product of a region in the row with any vector whose values along the row are `f`. -/
theorem inrow_dot {v : Nat → Int} {f : Nat → Int} (hv : v T.l = v T.h ∧ v T.r = v T.t ∧ ∀ q ∈ ls, v q.1 = v q.2)
    (hf : ∀ j ≤ ls.length + 1, v (place T.l T.r ls j) = f j) {i : Nat} (hi : i < ls.length) :
    rowSign u * gz (P ++ paint (row u T.l T.h T.r T.t ls) bs) v (inrow ls i) = 2 * f (i + 1) - f i - f (i + 2) := by
  obtain ⟨a1, a2, a3, a4⟩ := hT
  have hee : rowSign u * rowSign u = 1 := by cases u <;> rfl
  rw [gz_append, gz_far (A := P) fun C hC => ⟨inrow_low hls hi (hP C hC).1, inrow_low hls hi (hP C hC).2.2.1⟩, Int.zero_add,
    long_form hv.2.1 (by rw [inrow_low hls hi a3, inrow_low hls hi a4]) l1 hb hv.1
      (by rw [inrow_low hls hi a1, inrow_low hls hi a2]) (fun q hq => ⟨hv.2.2 q hq, inrow_pair hls hi q hq⟩),
    ← Int.mul_assoc, hee, Int.one_mul, ← lap (n := ls.length + 1) (by omega)]
  refine upto_congr fun j hj => ?_
  rw [hf j (by omega), hf (j + 1) (by omega), inrow_place hls a1 a3 hi j (by omega), inrow_place hls a1 a3 hi (j + 1) (by omega)]

omit hT hP in
theorem outer_dot {v w : List Int} {s s' : Int} (hv : Outer T M P v s) (hw : Outer T M P w s') (_ : 0 < ls.length) :
    rowSign u * gz (P ++ paint (row u T.l T.h T.r T.t ls) bs) (v.getD · 0) (w.getD · 0) = rowSign u * intForm P v w + s * s' := by
  have hee : rowSign u * rowSign u = 1 := by cases u <;> rfl
  have far : ∀ {v : List Int} {s : Int}, Outer T M P v s → ∀ q ∈ ls, v.getD q.1 0 = v.getD q.2 0 := fun h q hq => by
    have := flat_mem hq; rw [h.far (hls.2 _ this.1), h.far (hls.2 _ this.2)]
  rw [gz_append, gz_list, long_form (by rw [hv.r, hv.t]) (by rw [hw.r, hw.t]) l1 hb (by rw [hv.l, hv.h]) (by rw [hw.l, hw.h])
    (fun q hq => ⟨far hv q hq, far hw q hq⟩), Int.mul_add, ← Int.mul_assoc, hee, Int.one_mul]
  congr 1
  rw [upto_congr (g := fun i => (s * spot (ls.length + 1) i - s * spot (ls.length + 1) (i + 1)) *
      (s' * spot (ls.length + 1) i - s' * spot (ls.length + 1) (i + 1))) fun j hj => by
    rw [hv.place hls j (by omega), hv.place hls (j + 1) (by omega), hw.place hls j (by omega), hw.place hls (j + 1) (by omega)],
    lap_end (f := fun i => s * spot (ls.length + 1) i)]
  simp [spot]; grind

end

theorem dot_of {A : List Coloured} {e : Int} {N : Nat} {φ : (Nat → Int) → Nat → Int} {v w : Nat → Int}
    (h : ((dot N (φ v) (φ w) : Int) : Rat) = e * goeritz A (whole v) (whole w)) : dot N (φ v) (φ w) = e * gz A v w := by
  rw [goeritz_whole, ← Rat.intCast_mul] at h; exact Rat.intCast_inj.mp h

theorem clash_neg (a b : Nat) (c : List Int) : clash a b (c.map (- ·)) = clash a b c := by
  have h : ∀ i, (c.map (- ·)).getD i 0 = -c.getD i 0 := fun i => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases c[i]? <;> rfl
  simp only [clash, h, Int.neg_mul_neg]

theorem Temp.needs_three (OD : OwensDonaldson) {T : Temp} {u three : Bool} {M : Nat} {L : Layout} {rows : List OuterRow} {p a b : Nat}
    {ks : List (Nat × Nat)} {paths : List (List Nat)} {B : Nat} {G : List (List Int)}
    (h : T.crowded u three M L rows p a b ks paths B G = true) {ls : List Pair} (hls : NewPairs M ls) (hp : ls.length % 2 = if three then 0 else 1)
    (hB : B ≤ ls.length) {n : Nat} (hn : Unknots (T.fill u ls) n) : 3 ≤ n := by
  refine Classical.byContradiction fun hlt => ?_
  have hn : Unknots (T.fill u ls) 2 := by
    match n, hn with
    | 0, hn => exact hn.spare.spare
    | 1, hn => exact hn.spare
    | 2, hn => exact hn
    | n + 3, _ => omega
  simp only [Temp.crowded, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  have hT := Temp.below_iff.mp h2
  obtain ⟨hR, hT⟩ := hT
  have h0 : NewPairs M (short M three) := by cases three <;> exact ⟨by simp [short, flat], by simp [short, flat]; try omega⟩
  obtain ⟨bx, b0, bz0, e1, e2, H⟩ := Temp.all h1 h2 h0
  obtain ⟨bz, Gd, _, hb⟩ := H ls hls (by cases three <;> simp [short, Same2] at hp ⊢ <;> omega)
  obtain ⟨L', e3, hL'⟩ := Gd.fits
  rw [e1, List.drop_left' e2] at h3
  rw [e1, List.take_left' e2] at h4 h5 h7 h8 h11
  have hb0 : ∀ c ∈ b0 :: bz0, Lengthwise u c := by
    intro c hc
    have := List.all_eq_true.mp h3 c hc
    simpa [Lengthwise] using this
  have hb1 : ∀ c ∈ b0 :: bz, Lengthwise u c := by
    have h1 := hb0 b0 (by simp)
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h1
    · exact hb (Lengthwise u) h1 (next_lengthwise h1) (fun x hx => hb0 x (by simp [hx])) c hc
  have l1 : (b0 :: bz).length = ls.length + 1 := by
    have := Gd.len
    rw [Temp.fill, List.length_append, List.length_append, row_length] at this; omega
  clear hb H h3 hb0
  generalize hPd : paint T.rest bx = P at h4 h5 h7 h8 h11
  have a1 : paint (T.fill u ls) L'.bits = P ++ paint (row u T.l T.h T.r T.t ls) (b0 :: bz) := by
    rw [e3, ← hPd]; exact paint_append _ _ _ _ e2
  have hP : ∀ C ∈ P, C.a < M ∧ C.b < M ∧ C.c < M ∧ C.d < M := by rw [← hPd]; exact paint_lt (bits := bx) hR
  have hPs : ∀ C ∈ P, C.sign = rowSign u := fun C hC => by
    have := List.all_eq_true.mp h4 C hC; simpa using this
  generalize b0 :: bz = bs at l1 hb1 a1
  have he : rowSign u = 1 ∨ rowSign u = -1 := by cases u <;> simp [rowSign]
  have hcorr : rowSign u * total (·.corr) (P ++ paint (row u T.l T.h T.r T.t ls) bs) = ((alongs T ls ++ ks).length : Nat) + 4 := by
    have hee : rowSign u * rowSign u = 1 := by cases u <;> rfl
    rw [total_append, long_corr l1 hb1, Int.mul_add, h7, ← Int.mul_assoc, hee, List.length_append, alongs, List.length_map, List.length_range]
    omega
  obtain ⟨s1, s2⟩ := signature_known hL' a1 he (fun C hC => by
      rcases List.mem_append.mp hC with hC | hC
      · exact hPs C hC
      · exact long_sign hb1 C hC) (fun x hx hk => rank_zero hPs h5 l1 hb1 hx hk) hcorr hn
  obtain ⟨N, φ, x, f, hN, hφ, hφx, hx⟩ := OD _ L' 2 (rowSign u) he hL' hn (by rw [a1]; exact s1) (fun x _ => by rw [a1]; exact s2 x)
  rw [a1] at hN hφ hφx
  rw [hcorr, List.length_append, alongs, List.length_map, List.length_range] at hN
  have hN : N = ls.length + 1 + (ks.length + 4) := by omega
  -- the vectors
  let y : Nat → Nat → Int := fun i => match rows.getD i (.extra 0) with
    | .region v => φ (v.getD · 0)
    | .extra j => x j
  have hline : ∀ i < rows.length, (∃ v, rows.getD i (.extra 0) = .region v ∧ Outer T M P v (if i = p then 1 else 0) ∧
      rowSign u * intForm P v v + (if i = p then 2 else 0) ≤ B) ∨ ∃ j, rows.getD i (.extra 0) = .extra j ∧ j < 2 ∧ i ≠ p := by
    intro i hi
    have := List.all_eq_true.mp h8 i (List.mem_range.mpr hi)
    generalize rows.getD i (.extra 0) = q at this
    match q with
    | .region v =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := this
      exact .inl ⟨v, rfl, ⟨c1, c2, c3, c4, c5, c6⟩, c7⟩
    | .extra j => exact .inr ⟨j, rfl, by simpa using this⟩
  have hinrow : ∀ i < ls.length, Space _ _ := fun i hi => inrow_space hls hT hP l1 hb1 hi
  have hB5 : 5 ≤ B := h9.2.2.2
  -- products along the row
  have tt : ∀ i < ls.length, ∀ j < ls.length, dot N (φ (inrow ls i)) (φ (inrow ls j)) =
      2 * spot (i + 1) (j + 1) - spot (i + 1) j - spot (i + 1) (j + 2) := fun i hi j hj => by
    rw [dot_of (hφ _ _ (hinrow i hi) (hinrow j hj))]
    exact inrow_dot hls hT hP l1 hb1 ⟨by rw [inrow_low hls hi hT.1, inrow_low hls hi hT.2.1],
      by rw [inrow_low hls hi hT.2.2.1, inrow_low hls hi hT.2.2.2], inrow_pair hls hi⟩ (inrow_place hls hT.1 hT.2.2.1 hi) hj
  have ty : ∀ i < rows.length, ∀ j < ls.length, dot N (φ (inrow ls j)) (y i) = if i = p ∧ j + 1 = ls.length then -1 else 0 := by
    intro i hi j hj
    rcases hline i hi with ⟨v, e, O, _⟩ | ⟨q, e, hq, hip⟩
    · have hy : y i = φ (v.getD · 0) := by simp only [y, e]
      have hsp := O.space (u := u) hls l1 hb1
      rw [hy, dot_comm, dot_of (hφ _ _ hsp (hinrow j hj)),
        inrow_dot hls hT hP l1 hb1 (f := fun k => (if i = p then 1 else 0) * spot (ls.length + 1) k)
          ⟨by rw [O.l, O.h], by rw [O.r, O.t], fun q hq => by
            have := flat_mem hq; rw [O.far (hls.2 _ this.1), O.far (hls.2 _ this.2)]⟩ (O.place hls) hj]
      simp only [spot]
      by_cases e1 : i = p <;> by_cases e2 : j + 1 = ls.length
      · rw [if_pos e1, if_neg (show ¬ j + 1 = ls.length + 1 by omega), if_neg (show ¬ j = ls.length + 1 by omega),
          if_pos (show j + 2 = ls.length + 1 by omega), if_pos (show i = p ∧ j + 1 = ls.length from ⟨e1, e2⟩)]; rfl
      · rw [if_pos e1, if_neg (show ¬ j + 1 = ls.length + 1 by omega), if_neg (show ¬ j = ls.length + 1 by omega),
          if_neg (show ¬ j + 2 = ls.length + 1 by omega), if_neg (show ¬ (i = p ∧ j + 1 = ls.length) from fun h => e2 h.2)]; rfl
      · rw [if_neg e1, if_neg (show ¬ (i = p ∧ j + 1 = ls.length) from fun h => e1 h.1)]; simp
      · rw [if_neg e1, if_neg (show ¬ (i = p ∧ j + 1 = ls.length) from fun h => e1 h.1)]; simp
    · have hy : y i = x q := by simp only [y, e]
      rw [hy, (hφx _ (hinrow j hj) q hq).1, if_neg (fun h => hip h.1)]
  have yy : ∀ i < rows.length, ∀ j < rows.length, dot N (y i) (y j) =
      (rows.getD i (.extra 0)).with P (rowSign u) (rows.getD j (.extra 0)) + if i = p ∧ j = p then 1 else 0 := by
    intro i hi j hj
    rcases hline i hi with ⟨v, e, O, _⟩ | ⟨q, e, hq, hip⟩ <;> rcases hline j hj with ⟨v', e', O', _⟩ | ⟨q', e', hq', hjp⟩
    · have hy : y i = φ (v.getD · 0) := by simp only [y, e]
      have hy' : y j = φ (v'.getD · 0) := by simp only [y, e']
      rw [hy, hy', dot_of (hφ _ _ (O.space (u := u) hls l1 hb1) (O'.space (u := u) hls l1 hb1)),
        outer_dot hls l1 hb1 O O' (by omega), e, e', OuterRow.with]
      congr 1
      by_cases e1 : i = p <;> by_cases e2 : j = p <;> simp [e1, e2]
    · have hy : y i = φ (v.getD · 0) := by simp only [y, e]
      have hy' : y j = x q' := by simp only [y, e']
      rw [hy, hy', (hφx _ (O.space (u := u) hls l1 hb1) q' hq').1, e, e', if_neg (fun h => hjp h.2)]; rfl
    · have hy : y i = x q := by simp only [y, e]
      have hy' : y j = φ (v'.getD · 0) := by simp only [y, e']
      rw [hy, hy', dot_comm, (hφx _ (O'.space (u := u) hls l1 hb1) q hq).1, e, e', if_neg (fun h => hip h.1)]; rfl
    · have hy : y i = x q := by simp only [y, e]
      have hy' : y j = x q' := by simp only [y, e']
      rw [hy, hy', (hx q hq q' hq').1, e, e', OuterRow.with, if_neg (show ¬ (i = p ∧ j = p) from fun h => hip h.1), Int.add_zero]
  -- take the row away
  have small : ∀ i < rows.length, dot N (y i) (y i) + (if i = p then 1 else 0) ≤ B := by
    intro i hi
    rw [yy i hi i hi]
    rcases hline i hi with ⟨v, e, O, hv⟩ | ⟨q, e, hq, hip⟩
    · rw [e, OuterRow.with]; by_cases e1 : i = p
      · rw [if_pos e1] at hv ⊢; rw [if_pos ⟨e1, e1⟩]; omega
      · rw [if_neg e1] at hv ⊢; rw [if_neg (fun h => e1 h.1)]; omega
    · rw [e, OuterRow.with, if_pos rfl, if_neg hip, if_neg (fun h => hip h.1)]; omega
  have twos : Twos N ls.length fun i => φ (inrow ls i) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩
    · rw [tt i hi i hi]; simp [spot]
    · rw [tt i (by omega) (i + 1) hi]; simp [spot]
    · rw [tt i (by omega) j hj]; simp only [spot]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  obtain ⟨_, d, hd, hs⟩ := strip (k := rows.length) (p := p) (y := y) twos (by omega)
    (fun i hi j hj hne => by rw [ty i hi j hj, if_neg hne])
    (fun hp' => by rw [ty p hp' _ (by omega), if_pos (show p = p ∧ ls.length - 1 + 1 = ls.length from ⟨rfl, by omega⟩)])
    (fun i hi hip => by have := small i hi; rw [if_neg hip] at this; omega)
    (fun hp => by have := small p hp; rw [if_pos rfl] at this; omega)
  rw [show N - (ls.length + 1) = ks.length + 4 by omega] at hd hs
  -- what is left does not fit
  let cs : List Col := (List.range (ks.length + 4)).map fun q => fun i => y i (d q)
  have hG : Gram cs 0 G := by
    rw [← h11]
    refine gram_of (g := fun i j => (rows.getD i (.extra 0)).with P (rowSign u) (rows.getD (i + j) (.extra 0))) fun i j hij => ?_
    have h1 := yy i (by omega) (i + j) hij
    have h2 := hs i (by omega) (i + j) hij
    rw [tot_range, Nat.zero_add, Nat.zero_add]
    simp only [dot] at h1 h2 ⊢
    omega
  have hGl : G.length = rows.length := by rw [← h11]; simp [products]
  obtain ⟨_, ha, hb', _⟩ := h9
  have hab : y a = x 0 ∧ y b = x 1 := by
    have g : ∀ i, i < rows.length → rows.getD i (.extra 0) = rows.getD i (.extra 2) := fun i hi => by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    simp only [y]
    rw [g a ha, g b hb']
    revert h10
    generalize rows.getD a (.extra 2) = q1
    generalize rows.getD b (.extra 2) = q2
    intro h10
    split at h10
    · exact ⟨rfl, rfl⟩
    · contradiction
  refine run_sound (clash_neg a b) (fun c hc => ?_) (by simp [cs]) hG h12
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  rw [hGl]
  simp only [clash, decide_eq_false_iff_not, ne_eq, Decidable.not_not]
  rw [seg_getD _ ha, seg_getD _ hb', Nat.zero_add, Nat.zero_add, hab.1, hab.2]
  exact roots_apart (by have := (hx 0 (by omega) 0 (by omega)).1; simpa using this)
    (by have := (hx 1 (by omega) 1 (by omega)).1; simpa using this) (by have := (hx 0 (by omega) 1 (by omega)).1; simpa using this)
    (f := f 0) (by have := (hx 0 (by omega) 0 (by omega)).2; simpa using this)
    (by have := (hx 1 (by omega) 0 (by omega)).2; simpa using this) (hd q (List.mem_range.mp hq))

end KnotCert
