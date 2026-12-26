import KnotCert.Grow
import KnotCert.Quick

/-!
# Templates: diagrams with a row left open

`T.fill u ls` puts a row of `ls.length + 1` crossings into the template `T`. A move that uses
only crossings outside the row works for every row, once Lean has checked it for the shortest
row of each parity.
-/

namespace KnotCert

/-! ## Relabelling -/

theorem pairs_same (l : List Nat) : ∀ p ∈ l.zip l, p.1 = p.2 := by
  induction l with
  | nil => simp
  | cons a l ih => intro p hp; rw [List.zip_cons_cons] at hp; rcases List.mem_cons.mp hp with rfl | hp; rfl; exact ih p hp

theorem pairs_map (f : Nat → Nat) (l : List Nat) : ∀ p ∈ l.zip (l.map f), p.1 ∈ l ∧ p.2 = f p.1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro p hp; rw [List.map_cons, List.zip_cons_cons] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨by simp, rfl⟩
    · exact ⟨by simp [(ih p hp).1], (ih p hp).2⟩

/-- Reorder, take half turns, and rename. -/
theorem same_of {d : Diagram} {f : Nat → Nat} {w : List (Nat × Nat)} (h1 : (w.map (·.1)).Perm (List.range d.length))
    (h2 : ∀ x ∈ w, x.2 = 0 ∨ x.2 = 2)
    (hf : ∀ x ∈ labels (w.map fun x => rot (d.getD x.1 (0, 0, 0, 0)) x.2),
      ∀ y ∈ labels (w.map fun x => rot (d.getD x.1 (0, 0, 0, 0)) x.2), f x = f y → x = y) :
    sameDiagram d (mapLabels f (w.map fun x => rot (d.getD x.1 (0, 0, 0, 0)) x.2)) w = true := by
  have hl : w.length = d.length := by simpa using h1.length_eq
  simp only [sameDiagram, Bool.and_eq_true, beq_iff_eq, List.isPerm_iff, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨⟨hl, by simp [mapLabels, hl]⟩, h1⟩, h2⟩, ?_⟩
  rw [labels_map]
  intro p hp q hq
  obtain ⟨m1, e1⟩ := pairs_map f _ p hp
  obtain ⟨m2, e2⟩ := pairs_map f _ q hq
  rw [e1, e2, Bool.eq_iff_iff]; simp only [beq_iff_eq]
  exact ⟨fun h => by rw [h], hf _ m1 _ m2⟩

theorem equiv_map {d : Diagram} {f : Nat → Nat} (hf : ∀ x ∈ labels d, ∀ y ∈ labels d, f x = f y → x = y) :
    Equivalent d (mapLabels f d) := by
  have e : ((List.range d.length).map fun i => (i, 0)).map (fun x => rot (d.getD x.1 (0, 0, 0, 0)) x.2) = d := by
    rw [List.map_map]; exact range_getD d _
  have := same_of (d := d) (f := f) (w := (List.range d.length).map fun i => (i, 0))
    (by simp [List.map_map, Function.comp_def]) (by simp) (by rw [e]; exact hf)
  rw [e] at this
  exact .relabel _ this

theorem perm_index {d e : Diagram} (h : d.Perm e) :
    ∃ σ : List Nat, σ.Perm (List.range d.length) ∧ σ.map (fun i => d.getD i (0, 0, 0, 0)) = e := by
  induction h with
  | nil => exact ⟨[], .refl _, rfl⟩
  | @cons a d e _ ih =>
    obtain ⟨σ, h1, h2⟩ := ih
    refine ⟨0 :: σ.map (· + 1), ?_, ?_⟩
    · rw [List.length_cons, List.range_succ_eq_map]; exact (h1.map _).cons _
    · rw [List.map_cons, List.map_map, ← h2]; rfl
  | swap a b d =>
    refine ⟨1 :: 0 :: (List.range d.length).map (· + 2), ?_, ?_⟩
    · have : List.range (b :: a :: d).length = 0 :: 1 :: (List.range d.length).map (· + 2) := by
        rw [List.length_cons, List.length_cons, List.range_succ_eq_map, List.range_succ_eq_map, List.map_cons,
          List.map_map]; rfl
      rw [this]; exact .swap _ _ _
    · rw [List.map_cons, List.map_cons, List.map_map]
      have := range_getD d (0, 0, 0, 0)
      exact congrArg (fun x => a :: b :: x) this
  | @trans d e f _ _ ih1 ih2 =>
    obtain ⟨σ, h1, h2⟩ := ih1
    obtain ⟨τ, h3, h4⟩ := ih2
    have hl : σ.length = d.length := by simpa using h1.length_eq
    have hl' : e.length = σ.length := by rw [← h2]; simp
    refine ⟨τ.map (fun i => σ.getD i 0), ?_, ?_⟩
    · refine (h3.map _).trans ?_
      rw [hl']
      have : (List.range σ.length).map (fun i => σ.getD i 0) = σ := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rw [this]; exact h1
    · rw [← h4, List.map_map]
      refine List.map_congr_left fun i hi => ?_
      have : i < σ.length := by have := h3.mem_iff.mp hi; rw [List.mem_range] at this; omega
      subst h2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]

theorem equiv_perm {d e : Diagram} (h : d.Perm e) : Equivalent d e := by
  obtain ⟨σ, h1, h2⟩ := perm_index h
  have e1 : (σ.map fun i => (i, 0)).map (fun x => rot (d.getD x.1 (0, 0, 0, 0)) x.2) = e := by
    rw [List.map_map, ← h2]; rfl
  have := same_of (d := d) (f := id) (w := σ.map fun i => (i, 0))
    (by simpa [List.map_map, Function.comp_def] using h1) (by simp) (by intro x _ y _ h; exact h)
  rw [e1, mapLabels_id (f := id) fun _ _ => rfl] at this
  exact .relabel _ this

/-- Crossings may be read from the other end of the under strand. -/
theorem equiv_half : ∀ {d e : Diagram}, d.length = e.length →
    (∀ i < d.length, e.getD i (0, 0, 0, 0) = d.getD i (0, 0, 0, 0) ∨
      e.getD i (0, 0, 0, 0) = rot (d.getD i (0, 0, 0, 0)) 2) → Equivalent d e := by
  intro d e hl h
  let g : Nat → Nat := fun i => if e.getD i (0, 0, 0, 0) = d.getD i (0, 0, 0, 0) then 0 else 2
  have e1 : ((List.range d.length).map fun i => (i, g i)).map (fun x => rot (d.getD x.1 (0, 0, 0, 0)) x.2) = e := by
    rw [List.map_map, ← range_getD e (0, 0, 0, 0), ← hl]
    refine List.map_congr_left fun i hi => ?_
    have := h i (List.mem_range.mp hi)
    simp only [Function.comp, g]
    split
    · next h => rw [h]; rfl
    · next h' => exact (this.resolve_left h').symm
  have := same_of (d := d) (f := id) (w := (List.range d.length).map fun i => (i, g i))
    (by simp [List.map_map, Function.comp_def]) (by
      intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      simp only [g]; split <;> simp) (by intro x _ y _ h; exact h)
  rw [e1, mapLabels_id (f := id) fun _ _ => rfl] at this
  exact .relabel _ this

/-! ## Templates -/

/-- A diagram with a gap for a row. `l` and `h` are the lower and upper left end of the gap, and
`r` and `t` the lower and upper right end. -/
structure Temp where
  rest : Diagram
  l : Nat
  h : Nat
  r : Nat
  t : Nat
  deriving DecidableEq

def Temp.fill (T : Temp) (u : Bool) (ls : List Pair) : Diagram := T.rest ++ row u T.l T.h T.r T.t ls

def Temp.below (T : Temp) (M : Nat) : Bool :=
  (labels T.rest).all (· < M) && T.l < M && T.h < M && T.r < M && T.t < M

theorem Temp.below_iff {T : Temp} {M : Nat} : T.below M = true ↔
    (∀ x ∈ labels T.rest, x < M) ∧ T.l < M ∧ T.h < M ∧ T.r < M ∧ T.t < M := by
  simp [Temp.below, and_assoc]

/-- New names for the edges inside a row. -/
def NewPairs (M : Nat) (ls : List Pair) : Prop := (flat ls).Nodup ∧ ∀ x ∈ flat ls, M ≤ x

theorem Good.grow_to {X Y : Diagram} {u : Bool} {l h r t : Nat} {ls : List Pair} {bx : Bits}
    {b : Bool × Bool × Bool} (hb : bx.length = X.length) :
    ∀ (n : Nat) (ex : List Pair) (bz : Bits), ex.length = 2 * n →
    Good (X ++ row u l h r t ls ++ Y) (bx ++ b :: bz) → (flat (ex ++ ls)).Nodup →
    (∀ z ∈ flat ex, z ∉ labels X ∧ z ∉ labels Y ∧ z ≠ l ∧ z ≠ h ∧ z ≠ r ∧ z ≠ t) →
    ∃ bz', Good (X ++ row u l h r t (ex ++ ls) ++ Y) (bx ++ b :: bz') ∧
      (∀ P Q w m n, Linked (corners w (P ++ paint (row u l h r t ls) (b :: bz) ++ Q)) m n →
        Linked (corners w (P ++ paint (row u l h r t (ex ++ ls)) (b :: bz') ++ Q)) m n) ∧
      ∀ p : Bool × Bool × Bool → Prop, p b → p (nextBits u b) → (∀ x ∈ bz, p x) → ∀ x ∈ bz', p x
  | 0, ex, bz, hl, H, _, _ => by
    have : ex = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; exact ⟨bz, H, fun _ _ _ _ _ h => h, fun _ _ _ h => h⟩
  | n + 1, [], _, hl, _, _, _ => by simp at hl
  | n + 1, [_], _, hl, _, _, _ => by simp at hl; omega
  | n + 1, x :: y :: ex, bz, hl, H, hn, hf => by
    have hn' : (x.1 :: x.2 :: y.1 :: y.2 :: flat (ex ++ ls)).Nodup := hn
    have e : x.1 :: x.2 :: y.1 :: y.2 :: flat (ex ++ ls) = [x.1, x.2, y.1, y.2] ++ flat (ex ++ ls) := rfl
    rw [e] at hn'
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hn'
    have hf' : ∀ z ∈ [x.1, x.2, y.1, y.2] ++ flat ex,
        z ∉ labels X ∧ z ∉ labels Y ∧ z ≠ l ∧ z ≠ h ∧ z ≠ r ∧ z ≠ t := hf
    obtain ⟨bz', G, Lk, hp⟩ := Good.grow_to hb n ex bz (by simp at hl; omega) H n2
      fun z hz => hf' z (List.mem_append_right _ hz)
    refine ⟨nextBits u b :: b :: bz', ?_, fun P Q w m n H => linked_grow (Lk P Q w m n H), fun p h1 h2 h3 z hz => ?_⟩
    rotate_left
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact h2
      · exact h1
      · exact hp p h1 h2 h3 z hz
    refine G.grow hb n1 fun z hz hz' => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf' z (List.mem_append_left _ hz)
    simp only [labels_append, List.mem_append, mem_row] at hz'
    rcases hz' with (hz' | hz') | hz'
    · exact h1 hz'
    · rcases hz' with hz' | hz' | hz' | hz' | hz'
      · exact h3 hz'
      · exact h4 hz'
      · exact h5 hz'
      · exact h6 hz'
      · exact n3 z hz z hz' rfl
    · exact h2 hz'

theorem map_names {A B : List Pair} (hA : (flat A).Nodup) (hl : A.length = B.length) :
    A.map (onPair (names (flat A) (flat B))) = B :=
  flat_inj (by rw [flat_map]; exact names_map hA (by rw [flat_length, flat_length, hl]))

theorem Temp.map_fill (T : Temp) (u : Bool) (f : Nat → Nat) (ls : List Pair) :
    mapLabels f (T.fill u ls) = mapLabels f T.rest ++ row u (f T.l) (f T.h) (f T.r) (f T.t) (ls.map (onPair f)) := by
  rw [Temp.fill, mapLabels_append, row_map]

/-- The next length of the same parity. -/
def Same2 (a b : Nat) : Prop := a ≤ b ∧ (b - a) % 2 = 0

theorem Temp.all {T : Temp} {u : Bool} {M : Nat} {ls0 : List Pair} {L : Layout}
    (hc : quick (T.fill u ls0) L = true) (hM : T.below M = true) (h0 : NewPairs M ls0) :
    ∃ bx b bz0, L.bits = bx ++ b :: bz0 ∧ bx.length = T.rest.length ∧
      ∀ ls, NewPairs M ls → Same2 ls0.length ls.length →
      ∃ bz, Good (T.fill u ls) (bx ++ b :: bz) ∧ (∀ P w m n, (∀ C ∈ P, ∀ f : Nat → Nat, (∀ x < M, f x = x) → C.map f = C) →
        m < M → n < M →
        Linked (corners w (P ++ paint (row u T.l T.h T.r T.t ls0) (b :: bz0))) m n →
        Linked (corners w (P ++ paint (row u T.l T.h T.r T.t ls) (b :: bz))) m n) ∧
        ∀ p : Bool × Bool × Bool → Prop, p b → p (nextBits u b) → (∀ x ∈ bz0, p x) → ∀ x ∈ bz, p x := by
  have G := good_of_quick hc
  obtain ⟨hR, hl, hh, hr, ht⟩ := Temp.below_iff.mp hM
  obtain ⟨bx, b, bz0, e1, e2, _⟩ := split_bits (bits := L.bits) (n := T.rest.length) (m := ls0.length)
    (by rw [G.len, Temp.fill, List.length_append, row_length])
  refine ⟨bx, b, bz0, e1, e2, fun ls hls ⟨hle, hpar⟩ => ?_⟩
  rw [e1] at G
  let k := ls.length - ls0.length
  have hd : (ls.drop k).length = ls0.length := by simp [k]; omega
  have hsplit : ls.take k ++ ls.drop k = ls := List.take_append_drop _ _
  have hdM : ∀ x ∈ flat (ls.drop k), M ≤ x := fun x hx => hls.2 x (by
    rw [← hsplit, flat_append]; exact List.mem_append_right _ hx)
  have htM : ∀ x ∈ flat (ls.take k), M ≤ x := fun x hx => hls.2 x (by
    rw [← hsplit, flat_append]; exact List.mem_append_left _ hx)
  have hnd : (flat (ls.drop k)).Nodup := by
    have := hls.1; rw [← hsplit, flat_append] at this; exact (List.nodup_append.mp this).2.1
  let f := names (flat ls0) (flat (ls.drop k))
  have hfix : ∀ x < M, f x = x := fun x hx => names_out fun h => by have := h0.2 x h; omega
  have e3 : mapLabels f (T.fill u ls0) = T.fill u (ls.drop k) := by
    rw [Temp.map_fill, mapLabels_id fun x hx => hfix x (hR x hx), hfix _ hl, hfix _ hh, hfix _ hr, hfix _ ht,
      map_names h0.1 hd.symm]; rfl
  have G1 := G.map f (names_inj hnd (by rw [flat_length, flat_length, hd]) fun x hx hx' h => by
    have h1 := hdM x h
    simp only [Temp.fill, labels_append, List.mem_append, mem_row] at hx
    rcases hx with hx | hx | hx | hx | hx | hx
    · have := hR x hx; omega
    · omega
    · omega
    · omega
    · omega
    · exact hx' hx)
  rw [e3] at G1
  obtain ⟨bz, G2, Lk, hbits⟩ := Good.grow_to (X := T.rest) (Y := []) (u := u) (l := T.l) (h := T.h) (r := T.r) (t := T.t)
    (ls := ls.drop k) (b := b) e2 (k / 2) (ls.take k) bz0 (by simp [k]; omega)
    (by rw [List.append_nil]; exact G1) (by rw [hsplit]; exact hls.1) (fun z hz => by
      have := htM z hz
      refine ⟨fun h => by have := hR z h; omega, by simp [labels], ?_, ?_, ?_, ?_⟩ <;> omega)
  rw [hsplit, List.append_nil] at G2
  refine ⟨bz, G2, fun P w m n hP hm hn H => ?_, hbits⟩
  have := Lk P [] w m n
  rw [hsplit] at this; simp only [List.append_nil] at this
  refine this ?_
  have H := H.map f
  rw [hfix m hm, hfix n hn, ← corners_map, List.map_append, ← paint_map, row_map, hfix _ hl, hfix _ hh, hfix _ hr,
    hfix _ ht, map_names h0.1 hd.symm] at H
  have hP' : P.map (·.map f) = P := by
    have := List.map_congr_left (g := id) (l := P) fun C hC => hP C hC f hfix; rwa [List.map_id] at this
  rwa [hP'] at H

end KnotCert
