import KnotCert.Good

/-!
# Rows of crossings

`row u l h r t ls` is a row of `ls.length + 1` crossings of one kind, from the left ends `l`
(low) and `h` (high) to the right ends `r` and `t`. `ls` names the edges between them.
`Good.insert` says that a planar knot diagram stays one when a crossing becomes a row of three.
-/

namespace KnotCert

/-- A crossing from its corners, counterclockwise. The strand from south west to north east is
the under strand if `u`, and the over strand if not. -/
def col (u : Bool) (sw se ne nw : Nat) : Crossing :=
  if u then (sw, se, ne, nw) else (se, ne, nw, sw)

def row (u : Bool) (l h r t : Nat) : List (Nat × Nat) → Diagram
  | [] => [col u l r t h]
  | (a, b) :: ls => col u l a b h :: row u a b r t ls

/-- The bits of the crossing next to one in a row. -/
def nextBits (u : Bool) : Bool × Bool × Bool → Bool × Bool × Bool
  | (w, o, p) => if u then (w, !p, !o) else (w, p, o)

theorem paint_append : ∀ (X : Diagram) (bx : Bits) (Z : Diagram) (bz : Bits), bx.length = X.length →
    paint (X ++ Z) (bx ++ bz) = paint X bx ++ paint Z bz
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | (a, b, c, e) :: X, (w, o, p) :: bx, Z, bz, h => by
    simp only [List.cons_append, paint]; rw [paint_append X bx Z bz (by simpa using h)]

theorem split_bits {bits : Bits} {n m : Nat} (h : bits.length = n + (m + 1)) :
    ∃ bx b bz, bits = bx ++ b :: bz ∧ bx.length = n ∧ bz.length = m := by
  have h1 : (bits.drop n).length = m + 1 := by simp; omega
  cases h2 : bits.drop n with
  | nil => simp [h2] at h1
  | cons b bz =>
    refine ⟨bits.take n, b, bz, ?_, by simp; omega, by simpa [h2] using h1⟩
    rw [← h2, List.take_append_drop]

namespace Insert

/-! The tables give slots of the three crossings, numbered 0 to 11, for the slots 0 to 3 of the old one. -/

def moveT (u : Bool) (k : Nat) : Nat := (if u then [0, 9, 10, 3] else [8, 9, 2, 3]).getD k 0

def faceT (u : Bool) (k : Nat) : List Nat :=
  (if u then [[0, 4, 8], [9], [10, 6, 2], [3]] else [[8], [9, 5, 1], [2], [3, 7, 11]]).getD k []

def walkT (u : Bool) (k : Nat) : List Nat :=
  (if u then [[0, 7, 8], [9, 6, 1], [10, 5, 2], [3, 4, 11]]
    else [[8, 5, 0], [9, 4, 1], [2, 7, 10], [3, 6, 11]]).getD k []

/-- Where a slot of the diagram goes. `n` is the place of the crossing that becomes three. Its left
ends stay with the first of them, and its right ends go to the last. -/
def move (u : Bool) (n s : Nat) : Nat :=
  if s < 4 * n then s else if s < 4 * n + 4 then 4 * n + moveT u (s - 4 * n) else s + 8

/-- What a corner of a face becomes. -/
def face (u : Bool) (n s : Nat) : List Nat :=
  if s / 4 = n then (faceT u (s % 4)).map (4 * n + ·) else [move u n s]

/-- What a step of the walk becomes. -/
def walk (u : Bool) (n s : Nat) : List Nat :=
  if s / 4 = n then (walkT u (s % 4)).map (4 * n + ·) else [move u n s]

theorem moveT_lt : ∀ (u : Bool), ∀ k < 4, moveT u k < 12 := by decide
theorem moveT_inj : ∀ (u : Bool), ∀ k < 4, ∀ j < 4, moveT u k = moveT u j → k = j := by decide

theorem move_in (u : Bool) (n : Nat) {k : Nat} (h : k < 4) : move u n (4 * n + k) = 4 * n + moveT u k := by
  simp only [move]; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem move_out (u : Bool) {n s : Nat} (h : s / 4 ≠ n) : move u n s = if s < 4 * n then s else s + 8 := by
  simp only [move]; split
  · rfl
  · rw [if_neg (by omega)]

theorem move_inj {u : Bool} {n s t : Nat} (h : move u n s = move u n t) : s = t := by
  have key : ∀ s, (∃ k, k < 4 ∧ s = 4 * n + k) ∨ s / 4 ≠ n := fun s => by
    by_cases h : s / 4 = n
    · exact .inl ⟨s - 4 * n, by omega, by omega⟩
    · exact .inr h
  rcases key s with ⟨k, hk, rfl⟩ | hs <;> rcases key t with ⟨j, hj, rfl⟩ | ht
  · rw [move_in u n hk, move_in u n hj] at h
    rw [moveT_inj u k hk j hj (by omega)]
  · rw [move_in u n hk, move_out u ht] at h; have := moveT_lt u k hk; split at h <;> omega
  · rw [move_in u n hj, move_out u hs] at h; have := moveT_lt u j hj; split at h <;> omega
  · rw [move_out u hs, move_out u ht] at h; split at h <;> split at h <;> omega

section
variable {X Y : Diagram} {u : Bool} {l h r t p q p' q' : Nat}

abbrev old (X Y : Diagram) (u : Bool) (l h r t : Nat) : Diagram := X ++ col u l r t h :: Y
abbrev new (X Y : Diagram) (u : Bool) (l h r t p q p' q' : Nat) : Diagram :=
  X ++ col u l p q h :: col u p p' q' q :: col u p' r t q' :: Y

theorem get_old (i : Nat) (z : Crossing) : (old X Y u l h r t).getD i z =
    if i < X.length then X.getD i z else if i = X.length then col u l r t h
    else Y.getD (i - X.length - 1) z := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · next h => rw [List.getElem?_append_left h]
  · next h =>
    rw [List.getElem?_append_right (by omega)]
    split
    · next h' => subst h'; simp
    · next h' => rw [show i - X.length = (i - X.length - 1) + 1 by omega]; simp

theorem get_new (i : Nat) (z : Crossing) : (new X Y u l h r t p q p' q').getD i z =
    if i < X.length then X.getD i z else if i = X.length then col u l p q h
    else if i = X.length + 1 then col u p p' q' q else if i = X.length + 2 then col u p' r t q'
    else Y.getD (i - X.length - 3) z := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · next h => rw [List.getElem?_append_left h]
  · next h =>
    rw [List.getElem?_append_right (by omega)]
    split
    · next h' => subst h'; simp
    · split
      · next h' => subst h'; rw [show X.length + 1 - X.length = 1 by omega]; simp
      · split
        · next h' => subst h'; rw [show X.length + 2 - X.length = 2 by omega]; simp
        · rw [show i - X.length = (i - X.length - 3) + 3 by omega]; simp

theorem edge_at {d : Diagram} {i k : Nat} (hk : k < 4) {a b c e : Nat}
    (h : d.getD i (0, 0, 0, 0) = (a, b, c, e)) :
    edge d (4 * i + k) = if k = 0 then a else if k = 1 then b else if k = 2 then c else e := by
  simp only [edge, show (4 * i + k) / 4 = i by omega, show (4 * i + k) % 4 = k by omega, h]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

theorem edge_same {d e : Diagram} {s t : Nat} (hm : s % 4 = t % 4)
    (h : d.getD (s / 4) (0, 0, 0, 0) = e.getD (t / 4) (0, 0, 0, 0)) : edge d s = edge e t := by
  simp only [edge, hm, h]

/-- The edges of the three crossings. -/
theorem edges_new : ∀ k < 12, edge (new X Y u l h r t p q p' q') (4 * X.length + k) =
    (if u then [l, p, q, h, p, p', q', q, p', r, t, q'] else [p, q, h, l, p', q', q, p, r, t, q', p']).getD k 0 := by
  intro k hk
  have e0 := get_new (X := X) (Y := Y) (u := u) (l := l) (h := h) (r := r) (t := t) (p := p) (q := q)
    (p' := p') (q' := q')
  have h0 := e0 X.length (0, 0, 0, 0)
  have h1 := e0 (X.length + 1) (0, 0, 0, 0)
  have h2 := e0 (X.length + 2) (0, 0, 0, 0)
  simp only [Nat.lt_irrefl, if_false, if_true] at h0
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl] at h1
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl] at h2
  have c : (k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) ∨ (k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) ∨
      (k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11) := by omega
  cases u <;> simp only [col, Bool.false_eq_true, if_false, if_true] at h0 h1 h2 <;> rcases c with c | c | c
  · rcases c with rfl | rfl | rfl | rfl <;> exact edge_at (by decide) h0
  · rcases c with rfl | rfl | rfl | rfl
    · exact edge_at (k := 0) (by decide) h1
    · exact edge_at (k := 1) (by decide) h1
    · exact edge_at (k := 2) (by decide) h1
    · exact edge_at (k := 3) (by decide) h1
  · rcases c with rfl | rfl | rfl | rfl
    · exact edge_at (k := 0) (by decide) h2
    · exact edge_at (k := 1) (by decide) h2
    · exact edge_at (k := 2) (by decide) h2
    · exact edge_at (k := 3) (by decide) h2
  · rcases c with rfl | rfl | rfl | rfl <;> exact edge_at (by decide) h0
  · rcases c with rfl | rfl | rfl | rfl
    · exact edge_at (k := 0) (by decide) h1
    · exact edge_at (k := 1) (by decide) h1
    · exact edge_at (k := 2) (by decide) h1
    · exact edge_at (k := 3) (by decide) h1
  · rcases c with rfl | rfl | rfl | rfl
    · exact edge_at (k := 0) (by decide) h2
    · exact edge_at (k := 1) (by decide) h2
    · exact edge_at (k := 2) (by decide) h2
    · exact edge_at (k := 3) (by decide) h2

theorem edges_old : ∀ k < 4, edge (old X Y u l h r t) (4 * X.length + k) =
    (if u then [l, r, t, h] else [r, t, h, l]).getD k 0 := by
  intro k hk
  have := get_old (X := X) (Y := Y) (u := u) (l := l) (h := h) (r := r) (t := t) X.length (0, 0, 0, 0)
  simp only [Nat.lt_irrefl, if_false, if_true] at this
  have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  cases u <;> simp only [col, Bool.false_eq_true, if_false, if_true] at this <;>
    rw [edge_at hk this] <;> rcases h4 with rfl | rfl | rfl | rfl <;> rfl

theorem edge_move (s : Nat) :
    edge (new X Y u l h r t p q p' q') (move u X.length s) = edge (old X Y u l h r t) s := by
  by_cases hn : s / 4 = X.length
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k < 4 ∧ s = 4 * X.length + k := ⟨s - 4 * X.length, by omega, by omega⟩
    rw [move_in u _ hk, edges_new _ (moveT_lt u k hk), edges_old k hk]
    have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    cases u <;> rcases h4 with rfl | rfl | rfl | rfl <;> rfl
  · rw [move_out u hn]
    split
    · refine edge_same rfl ?_
      rw [get_new, get_old, if_pos (by omega), if_pos (by omega)]
    · refine edge_same (by omega) ?_
      rw [get_new, get_old, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
      congr 1; omega

/-! ### The walk -/

theorem follows_append {d : Diagram} : ∀ {A B : List Nat} {a b : Nat}, follows d A = true →
    follows d B = true → A.getLast? = some a → B.head? = some b → edge d (round a 2) = edge d b →
    follows d (A ++ B) = true
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | _, [], _, _, _, _, _, h, _ => by simp at h
  | [x], y :: B, a, b, h1, h2, h3, h4, h5 => by
    simp only [List.getLast?_singleton, Option.some.injEq, List.head?_cons] at h3 h4
    subst h3 h4
    simp only [follows, decide_eq_true_eq] at h1
    simp only [List.cons_append, List.nil_append, follows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨h1, h5⟩, h2⟩
  | x :: x' :: A, y :: B, a, b, h1, h2, h3, h4, h5 => by
    simp only [follows, Bool.and_eq_true] at h1
    have := follows_append h1.2 h2 (by simpa using h3) h4 h5
    simp only [List.cons_append, follows, Bool.and_eq_true] at this ⊢
    exact ⟨h1.1, this⟩

theorem round_at (n k j : Nat) : round (4 * n + k) j = 4 * n + (k / 4 * 4 + (k + j) % 4) := by
  simp only [round]; omega

theorem move_round (u : Bool) {n s : Nat} (h : s / 4 ≠ n) (j : Nat) :
    round (move u n s) j = move u n (round s j) := by
  rw [move_out u h, move_out u (s := round s j) (by rw [round_div]; exact h)]
  by_cases hs : s < 4 * n
  · rw [if_pos hs, if_pos (by simp only [round]; omega)]
  · rw [if_neg hs, if_neg (by simp only [round]; omega)]; simp only [round]; omega

theorem slots {n s : Nat} (h : s / 4 = n) : ∃ k, k < 4 ∧ s = 4 * n + k := ⟨s - 4 * n, by omega, by omega⟩

theorem walk_block {s : Nat} (hs : s / 4 < (old X Y u l h r t).length) :
    follows (new X Y u l h r t p q p' q') (walk u X.length s) = true ∧
    (walk u X.length s).head? = some (move u X.length s) ∧
    ∃ z, (walk u X.length s).getLast? = some z ∧
      edge (new X Y u l h r t p q p' q') (round z 2) = edge (old X Y u l h r t) (round s 2) := by
  have hl : (new X Y u l h r t p q p' q').length = (old X Y u l h r t).length + 2 := by
    simp [new, old]; omega
  have hX : X.length < (old X Y u l h r t).length := by simp [old]
  by_cases hn : s / 4 = X.length
  · obtain ⟨k, hk, rfl⟩ := slots hn
    have e1 : (4 * X.length + k) % 4 = k := by omega
    have lt : ∀ j < 12, (4 * X.length + j) / 4 < (new X Y u l h r t p q p' q').length := by
      intro j hj; rw [hl]; omega
    have key := edges_new (X := X) (Y := Y) (u := u) (l := l) (h := h) (r := r) (t := t) (p := p) (q := q)
      (p' := p') (q' := q')
    simp only [walk, hn, if_true, e1, move_in u _ hk, round_at]
    rw [edges_old _ (by omega)]
    have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    refine ⟨?_, ?_, 4 * X.length + (walkT u k).getLastD 0, ?_, ?_⟩
    · cases u <;> rcases h4 with rfl | rfl | rfl | rfl <;>
      · simp only [walkT, Bool.false_eq_true, if_false, if_true, List.getD_cons_zero, List.getD_cons_succ,
          List.map_cons, List.map_nil, follows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, round_at]
        refine ⟨⟨lt _ (by decide), ?_⟩, ⟨lt _ (by decide), ?_⟩, lt _ (by decide)⟩ <;>
          rw [key _ (by decide), key _ (by decide)] <;> rfl
    · cases u <;> rcases h4 with rfl | rfl | rfl | rfl <;> rfl
    · cases u <;> rcases h4 with rfl | rfl | rfl | rfl <;> rfl
    · rw [round_at]
      cases u <;> rcases h4 with rfl | rfl | rfl | rfl <;> (rw [key _ (by decide)]; rfl)
  · simp only [walk, hn, if_false]
    refine ⟨?_, rfl, move u X.length s, rfl, by rw [move_round u hn, edge_move]⟩
    simp only [follows, decide_eq_true_eq, hl, move_out u hn]; split <;> omega

theorem walk_follows : ∀ {W : List Nat}, follows (old X Y u l h r t) W = true →
    follows (new X Y u l h r t p q p' q') (W.flatMap (walk u X.length)) = true
  | [], _ => rfl
  | [s], hW => by
    simpa using (walk_block (p := p) (q := q) (p' := p') (q' := q') (follows_lt hW s (by simp))).1
  | s :: s' :: W, hW => by
    obtain ⟨h1, _, z, h2, h3⟩ := walk_block (p := p) (q := q) (p' := p') (q' := q') (follows_lt hW s (by simp))
    have h4 := (walk_block (p := p) (q := q) (p' := p') (q' := q') (follows_lt hW s' (by simp))).2.1
    simp only [follows, Bool.and_eq_true, beq_iff_eq] at hW
    refine follows_append h1 (walk_follows hW.2) h2 (b := move u X.length s') ?_ ?_
    · change (walk u X.length s' ++ _).head? = _; rw [List.head?_append, h4]; rfl
    · rw [h3, hW.1.2, edge_move]

/-! ### The faces -/

def Near (d : Diagram) (s t : Nat) : Prop := edge d (round s 1) = edge d t ∧ round s 1 ≠ t

def Steps (d : Diagram) : List Nat → Prop
  | s :: t :: W => Near d s t ∧ Steps d (t :: W)
  | _ => True

theorem goesRound_iff {d : Diagram} {x : Nat} : ∀ {W : List Nat},
    goesRound d x W = true ↔ Steps d W ∧ ∃ z, W.getLast? = some z ∧ Near d z x
  | [] => by simp [goesRound]
  | [s] => by simp [goesRound, Steps, Near]
  | s :: t :: W => by
    simp only [goesRound, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, goesRound_iff (W := t :: W), Steps, Near,
      List.getLast?_cons_cons, and_assoc]

theorem steps_append {d : Diagram} : ∀ {A B : List Nat} {a b : Nat}, Steps d A → Steps d B →
    A.getLast? = some a → B.head? = some b → Near d a b → Steps d (A ++ B)
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | _, [], _, _, _, _, _, h, _ => by simp at h
  | [x], y :: B, a, b, _, h2, h3, h4, h5 => by
    simp only [List.getLast?_singleton, Option.some.injEq, List.head?_cons] at h3 h4
    subst h3 h4; exact ⟨h5, h2⟩
  | x :: x' :: A, y :: B, a, b, h1, h2, h3, h4, h5 =>
    ⟨h1.1, steps_append (A := x' :: A) h1.2 h2 (by simpa using h3) h4 h5⟩

theorem face_block (s : Nat) :
    Steps (new X Y u l h r t p q p' q') (face u X.length s) ∧
    (face u X.length s).head? = some (move u X.length s) ∧
    ∃ z, (face u X.length s).getLast? = some z ∧ round z 1 = move u X.length (round s 1) := by
  by_cases hn : s / 4 = X.length
  · obtain ⟨k, hk, rfl⟩ := slots hn
    have e1 : (4 * X.length + k) % 4 = k := by omega
    have key := edges_new (X := X) (Y := Y) (u := u) (l := l) (h := h) (r := r) (t := t) (p := p) (q := q)
      (p' := p') (q' := q')
    simp only [face, hn, if_true, e1, move_in u _ hk, round_at]
    rw [move_in u _ (by omega)]
    have h4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    refine ⟨?_, ?_, 4 * X.length + (faceT u k).getLastD 0, ?_, ?_⟩
    · cases u <;> rcases h4 with rfl | rfl | rfl | rfl <;>
        simp only [faceT, Bool.false_eq_true, if_false, if_true, List.getD_cons_zero, List.getD_cons_succ,
          List.map_cons, List.map_nil, Steps, Near, and_true, round_at] <;>
        refine ⟨⟨?_, by omega⟩, ⟨?_, by omega⟩⟩ <;>
          rw [key _ (by decide), key _ (by decide)] <;> rfl
    · cases u <;> rcases h4 with rfl | rfl | rfl | rfl <;> rfl
    · cases u <;> rcases h4 with rfl | rfl | rfl | rfl <;> rfl
    · rw [round_at]
      cases u <;> rcases h4 with rfl | rfl | rfl | rfl <;> rfl
  · simp only [face, hn, if_false]
    exact ⟨trivial, rfl, move u X.length s, rfl, move_round u hn 1⟩

theorem near_move {s s' z : Nat} (h1 : Near (old X Y u l h r t) s s')
    (h2 : round z 1 = move u X.length (round s 1)) :
    Near (new X Y u l h r t p q p' q') z (move u X.length s') :=
  ⟨by rw [h2, edge_move, edge_move]; exact h1.1, by rw [h2]; exact fun e => h1.2 (move_inj e)⟩

theorem face_steps : ∀ {W : List Nat}, Steps (old X Y u l h r t) W →
    Steps (new X Y u l h r t p q p' q') (W.flatMap (face u X.length)) ∧
    ∀ z, W.getLast? = some z → ∃ z', (W.flatMap (face u X.length)).getLast? = some z' ∧
      round z' 1 = move u X.length (round z 1)
  | [], _ => ⟨trivial, by simp⟩
  | [s], _ => by
    obtain ⟨h1, _, h3⟩ := face_block (X := X) (Y := Y) (u := u) (l := l) (h := h) (r := r) (t := t) (p := p)
      (q := q) (p' := p') (q' := q') s
    simpa using ⟨h1, h3⟩
  | s :: s' :: W, hW => by
    obtain ⟨h1, _, z, h2, h3⟩ := face_block (X := X) (Y := Y) (u := u) (l := l) (h := h) (r := r) (t := t)
      (p := p) (q := q) (p' := p') (q' := q') s
    have h4 := (face_block (X := X) (Y := Y) (u := u) (l := l) (h := h) (r := r) (t := t)
      (p := p) (q := q) (p' := p') (q' := q') s').2.1
    obtain ⟨h5, h6⟩ := face_steps (W := s' :: W) hW.2
    refine ⟨steps_append h1 h5 h2 (b := move u X.length s') ?_ (near_move hW.1 h3), fun y hy => ?_⟩
    · change (face u X.length s' ++ _).head? = _; rw [List.head?_append, h4]; rfl
    · obtain ⟨z', h7, h8⟩ := h6 y (by simpa using hy)
      exact ⟨z', by rw [List.flatMap_cons, List.getLast?_append, h7]; rfl, h8⟩

theorem face_round {f : List Nat} (hf : goesRound (old X Y u l h r t) (f.headD 0) f = true) :
    goesRound (new X Y u l h r t p q p' q') ((f.flatMap (face u X.length)).headD 0)
      (f.flatMap (face u X.length)) = true := by
  obtain ⟨h1, z, h2, h3⟩ := goesRound_iff.mp hf
  obtain ⟨h4, h5⟩ := face_steps (p := p) (q := q) (p' := p') (q' := q') h1
  obtain ⟨z', h6, h7⟩ := h5 z h2
  refine goesRound_iff.mpr ⟨h4, z', h6, ?_⟩
  cases f with
  | nil => simp at h2
  | cons s f =>
    have h8 := (face_block (X := X) (Y := Y) (u := u) (l := l) (h := h) (r := r) (t := t)
      (p := p) (q := q) (p' := p') (q' := q') s).2.1
    have : ((s :: f).flatMap (face u X.length)).headD 0 = move u X.length s := by
      rw [List.headD_eq_head?_getD, List.flatMap_cons, List.head?_append, h8]; rfl
    rw [this]; exact near_move h3 h7
end

/-! ### Putting it together -/

section
variable {X Y : Diagram} {u : Bool} {l h r t p q p' q' : Nat}

def extra (u : Bool) : List (List Nat) :=
  if u then [[1, 7], [5, 11]] else [[0, 6], [4, 10]]

theorem extra_round : ∀ f ∈ (extra u).map (·.map (4 * X.length + ·)),
    goesRound (new X Y u l h r t p q p' q') (f.headD 0) f = true := by
  have key := edges_new (X := X) (Y := Y) (u := u) (l := l) (h := h) (r := r) (t := t) (p := p) (q := q)
    (p' := p') (q' := q')
  intro f hf
  cases u <;> simp only [extra, Bool.false_eq_true, if_false, if_true, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hf <;> rcases hf with rfl | rfl <;>
    (simp only [List.headD_cons, goesRound, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, round_at]
     refine ⟨⟨?_, by omega⟩, ⟨?_, by omega⟩⟩ <;> rw [key _ (by decide), key _ (by decide)] <;> rfl)

theorem range_split (n m : Nat) : List.range (4 * (n + (m + 1))) =
    List.range (4 * n) ++ (List.range 4).map (4 * n + ·) ++ (List.range (4 * m)).map (4 * n + 4 + ·) := by
  rw [show 4 * (n + (m + 1)) = 4 * n + (4 + 4 * m) by omega, List.range_add, List.range_add,
    List.map_append, List.map_map, List.append_assoc]
  congr 2
  exact List.map_congr_left fun x _ => by simp only [Function.comp]; omega

theorem range_split' (n m : Nat) : List.range (4 * (n + (m + 1) + 2)) =
    List.range (4 * n) ++ (List.range 12).map (4 * n + ·) ++ (List.range (4 * m)).map (4 * n + 12 + ·) := by
  rw [show 4 * (n + (m + 1) + 2) = 4 * n + (12 + 4 * m) by omega, List.range_add, List.range_add,
    List.map_append, List.map_map, List.append_assoc]
  congr 2
  exact List.map_congr_left fun x _ => by simp only [Function.comp]; omega

theorem flatMap_single {f : Nat → List Nat} {g : Nat → Nat} : ∀ {L : List Nat},
    (∀ x ∈ L, f x = [g x]) → L.flatMap f = L.map g
  | [], _ => rfl
  | x :: L, h => by
    rw [List.flatMap_cons, h x (by simp), flatMap_single fun y hy => h y (by simp [hy])]; rfl

theorem table_perm : ∀ (u : Bool), ((List.range 4).flatMap (faceT u) ++ (extra u).flatten).Perm (List.range 12) := by
  decide

theorem faces_perm (u : Bool) (n m : Nat) {F : List (List Nat)}
    (hF : F.flatten.Perm (List.range (4 * (n + (m + 1))))) :
    (F.map (·.flatMap (face u n)) ++ (extra u).map (·.map (4 * n + ·))).flatten.Perm
      (List.range (4 * (n + (m + 1) + 2))) := by
  have e1 : (F.map (·.flatMap (face u n))).flatten = F.flatten.flatMap (face u n) := by
    clear hF
    induction F with
    | nil => rfl
    | cons f F ih => rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.flatMap_append, ih]
  have a1 : (List.range (4 * n)).flatMap (face u n) = List.range (4 * n) := by
    rw [flatMap_single (g := id), List.map_id]
    intro x hx; have := List.mem_range.mp hx
    simp only [face]; rw [if_neg (by omega), move_out u (by omega), if_pos this]; rfl
  have a2 : ((List.range 4).map (4 * n + ·)).flatMap (face u n) =
      ((List.range 4).flatMap (faceT u)).map (4 * n + ·) := by
    have : ∀ k < 4, face u n (4 * n + k) = (faceT u k).map (4 * n + ·) := by
      intro k hk; simp only [face]; rw [if_pos (by omega)]; congr 2; omega
    show face u n (4 * n + 0) ++ (face u n (4 * n + 1) ++ (face u n (4 * n + 2) ++ (face u n (4 * n + 3) ++ []))) = _
    rw [this 0 (by omega), this 1 (by omega), this 2 (by omega), this 3 (by omega)]
    simp only [← List.map_append, List.append_nil]; congr 1; cases u <;> rfl
  have a3 : ((List.range (4 * m)).map (4 * n + 4 + ·)).flatMap (face u n) =
      (List.range (4 * m)).map (4 * n + 12 + ·) := by
    rw [List.flatMap_map]
    refine flatMap_single fun x _ => ?_
    simp only [face]; rw [if_neg (by omega), move_out u (by omega), if_neg (by omega)]; congr 1; omega
  have a4 : ((extra u).map (·.map (4 * n + ·))).flatten = (extra u).flatten.map (4 * n + ·) := by
    rw [List.map_flatten]
  rw [List.flatten_append, e1, a4, range_split']
  refine ((hF.flatMap_right _).append_right _).trans ?_
  rw [range_split, List.flatMap_append, List.flatMap_append, a1, a2, a3]
  simp only [List.append_assoc]
  refine List.Perm.append_left _ ?_
  refine (List.Perm.append_left _ List.perm_append_comm).trans ?_
  rw [← List.append_assoc, ← List.map_append]
  exact ((table_perm u).map _).append_right _

def names (l h r t p q p' q' : Nat) (i : Nat) : Nat := [l, h, r, t, p, q, p', q'].getD i 0

/-- The four new edges, each at one of its ends. -/
def newEnds (u : Bool) (b : Bool × Bool × Bool) (p q p' q' : Nat) : List End :=
  let A := (paint [col u 0 1 2 3] [b]).flatMap Coloured.ends
  let B := (paint [col u 0 1 2 3] [nextBits u b]).flatMap Coloured.ends
  let at' := fun (H : List End) i => (H.find? (·.1 == i)).getD (0, false, false)
  [(p, (at' A 1).2), (q, (at' A 2).2), (p', (at' B 1).2), (q', (at' B 2).2)]

theorem ends_table : ∀ (u b1 b2 b3 : Bool),
    ((paint [col u 0 4 5 1, col u 4 6 7 5, col u 6 2 3 7] [(b1, b2, b3), nextBits u (b1, b2, b3), (b1, b2, b3)]).flatMap
      Coloured.ends).Perm
    ((paint [col u 0 2 3 1] [(b1, b2, b3)]).flatMap Coloured.ends ++ both (newEnds u (b1, b2, b3) 4 5 6 7)) := by
  decide

theorem ends_perm (u : Bool) (b : Bool × Bool × Bool) (l h r t p q p' q' : Nat) :
    (allEnds (paint [col u l p q h, col u p p' q' q, col u p' r t q'] [b, nextBits u b, b])).Perm
    (allEnds (paint [col u l r t h] [b]) ++ both (newEnds u b p q p' q')) := by
  obtain ⟨b1, b2, b3⟩ := b
  have := (ends_table u b1 b2 b3).map fun e => (names l h r t p q p' q' e.1, e.2)
  cases u <;> exact this

theorem allEnds_append (A B : List Coloured) : allEnds (A ++ B) = allEnds A ++ allEnds B := by
  simp [allEnds]

theorem both_append (A B : List End) : both (A ++ B) = both A ++ both B := by simp [both]

theorem move_mem_walk (s : Nat) {W : List Nat} (hs : s ∈ W) : move u n s ∈ W.flatMap (walk u n) := by
  refine List.mem_flatMap.mpr ⟨s, hs, ?_⟩
  simp only [walk]; split
  · next h =>
    obtain ⟨k, hk, rfl⟩ := slots h
    rw [move_in u n hk, show (4 * n + k) % 4 = k by omega]
    refine List.mem_map_of_mem ?_
    have : ∀ (u : Bool), ∀ k < 4, moveT u k ∈ walkT u k := by decide
    exact this u k hk
  · simp

theorem block_mem {n k j : Nat} (hk : k < 4) (hj : j ∈ walkT u k) {W : List Nat} (hs : 4 * n + k ∈ W) :
    4 * n + j ∈ W.flatMap (walk u n) := by
  refine List.mem_flatMap.mpr ⟨_, hs, ?_⟩
  simp only [walk]; rw [if_pos (by omega), show (4 * n + k) % 4 = k by omega]
  exact List.mem_map_of_mem hj

def meets (u : Bool) (c e k : Nat) : Prop := 4 * c + e ∈ walkT u k ∨ 4 * c + e + 2 ∈ walkT u k

instance (u : Bool) (c e k : Nat) : Decidable (meets u c e k) := by unfold meets; infer_instance

theorem visit_table : ∀ (u : Bool), ∀ c < 3, ∀ e < 2,
    (meets u c e 0 ∧ meets u c e 2) ∨ (meets u c e 1 ∧ meets u c e 3) := by decide

theorem visits_insert {n N : Nat} {W : List Nat} (hV : Visits N W) (hn : n < N) :
    Visits (N + 2) (W.flatMap (walk u n)) := by
  intro i hi
  have far : ∀ i' < N, i' ≠ n → ∀ k < 4, 4 * i' + k ∈ W →
      4 * (if i' < n then i' else i' + 2) + k ∈ W.flatMap (walk u n) := by
    intro i' _ hne k hk hs
    have := move_mem_walk (u := u) (n := n) _ hs
    rw [move_out u (by omega)] at this
    split
    · rwa [if_pos (by omega)] at this
    · rw [if_neg (by omega)] at this; rwa [show 4 * (i' + 2) + k = 4 * i' + k + 8 by omega]
  have done : ∀ i' < N, i' ≠ n → i = (if i' < n then i' else i' + 2) →
      (4 * i ∈ W.flatMap (walk u n) ∨ 4 * i + 2 ∈ W.flatMap (walk u n)) ∧
      (4 * i + 1 ∈ W.flatMap (walk u n) ∨ 4 * i + 3 ∈ W.flatMap (walk u n)) := by
    intro i' h1 h2 h3
    obtain ⟨h4, h5⟩ := hV i' h1
    rw [h3]
    exact ⟨h4.imp (far i' h1 h2 0 (by omega)) (far i' h1 h2 2 (by omega)),
      h5.imp (far i' h1 h2 1 (by omega)) (far i' h1 h2 3 (by omega))⟩
  by_cases h1 : i < n
  · exact done i (by omega) (by omega) (by rw [if_pos h1])
  by_cases h2 : n + 2 < i
  · exact done (i - 2) (by omega) (by omega) (by rw [if_neg (by omega)]; omega)
  obtain ⟨h4, h5⟩ := hV n hn
  have b : ∀ k < 4, 4 * n + k ∈ W → ∀ j ∈ walkT u k, 4 * n + j ∈ W.flatMap (walk u n) :=
    fun k hk hs j hj => block_mem hk hj hs
  have got : ∀ c < 3, ∀ e < 2, 4 * n + (4 * c + e) ∈ W.flatMap (walk u n) ∨
      4 * n + (4 * c + e + 2) ∈ W.flatMap (walk u n) := by
    intro c hc e he
    rcases visit_table u c hc e he with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · rcases h4 with h | h
      · exact h6.imp (b 0 (by omega) h _) (b 0 (by omega) h _)
      · exact h7.imp (b 2 (by omega) h _) (b 2 (by omega) h _)
    · rcases h5 with h | h
      · exact h6.imp (b 1 (by omega) h _) (b 1 (by omega) h _)
      · exact h7.imp (b 3 (by omega) h _) (b 3 (by omega) h _)
  have h3 := got (i - n) (by omega) 0 (by omega)
  have h6 := got (i - n) (by omega) 1 (by omega)
  have h7 : 4 * n + 4 * (i - n) = 4 * i := by omega
  simp only [← Nat.add_assoc, h7] at h3 h6
  exact ⟨h3, h6⟩

/-- A crossing may become a row of three. -/
theorem _root_.KnotCert.Good.insert {bx bz : Bits} {b : Bool × Bool × Bool}
    (H : Good (old X Y u l h r t) (bx ++ b :: bz)) (hb : bx.length = X.length)
    (hn : [p, q, p', q'].Nodup) (hf : ∀ x ∈ [p, q, p', q'], x ∉ labels (old X Y u l h r t)) :
    Good (new X Y u l h r t p q p' q') (bx ++ b :: nextBits u b :: b :: bz) := by
  have hl : (new X Y u l h r t p q p' q').length = (old X Y u l h r t).length + 2 := by
    simp [new, old]; omega
  have hm : (old X Y u l h r t).length = X.length + (Y.length + 1) := by simp [old]
  have key := edges_new (X := X) (Y := Y) (u := u) (l := l) (h := h) (r := r) (t := t) (p := p) (q := q)
    (p' := p') (q' := q')
  obtain ⟨E, W, hp, hnd, hw, hF, hV⟩ := H.walks
  obtain ⟨F, h1, h2, h3⟩ := H.faces
  have hE : ∀ x ∈ E.map (·.1), x ∈ labels (old X Y u l h r t) := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨s, hs, hsx⟩ := List.mem_map.mp (hw y hy)
    rw [← hsx]; exact edge_mem (follows_lt hF s hs)
  refine ⟨?_, ⟨E ++ newEnds u b p q p' q', W.flatMap (walk u X.length), ?_, ?_, ?_, walk_follows hF, ?_⟩,
    ⟨F.map (·.flatMap (face u X.length)) ++ (extra u).map (·.map (4 * X.length + ·)), ?_, ?_, ?_⟩⟩
  · have := H.len; simp only [List.length_append, List.length_cons] at this ⊢; omega
  · rw [both_append]
    refine List.Perm.trans ?_ (hp.append_right _)
    have e1 : paint (old X Y u l h r t) (bx ++ b :: bz) = paint X bx ++ (paint [col u l r t h] [b] ++ paint Y bz) := by
      rw [old, paint_append _ _ _ _ hb]; congr 1
    have e2 : paint (new X Y u l h r t p q p' q') (bx ++ b :: nextBits u b :: b :: bz) = paint X bx ++
        (paint [col u l p q h, col u p p' q' q, col u p' r t q'] [b, nextBits u b, b] ++ paint Y bz) := by
      rw [new, paint_append _ _ _ _ hb]; congr 1
    rw [e1, e2]; simp only [allEnds_append, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine ((ends_perm u b l h r t p q p' q').append_right _).trans ?_
    rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨hnd, hn, fun x hx y hy e => ?_⟩
    exact hf y hy (e ▸ hE x hx)
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨s, hs, hsx⟩ := List.mem_map.mp (hw x hx)
      exact List.mem_map.mpr ⟨_, move_mem_walk s hs, by rw [edge_move, hsx]⟩
    · obtain ⟨h4, h5⟩ := hV X.length (by omega)
      have c : ∀ k < 4, 4 * X.length + k ∈ W → ∀ j ∈ walkT u k, ∀ y,
          edge (new X Y u l h r t p q p' q') (4 * X.length + j) = y →
          y ∈ (W.flatMap (walk u X.length)).map (edge (new X Y u l h r t p q p' q')) :=
        fun k hk hs j hj y hy => List.mem_map.mpr ⟨_, block_mem hk hj hs, hy⟩
      simp only [newEnds, List.mem_cons, List.not_mem_nil, or_false] at hx
      have h6 : (p ∈ (W.flatMap (walk u X.length)).map (edge (new X Y u l h r t p q p' q')) ∧
          q' ∈ (W.flatMap (walk u X.length)).map (edge (new X Y u l h r t p q p' q'))) ∧
          (q ∈ (W.flatMap (walk u X.length)).map (edge (new X Y u l h r t p q p' q')) ∧
          p' ∈ (W.flatMap (walk u X.length)).map (edge (new X Y u l h r t p q p' q'))) := by
        cases u
        · refine ⟨h4.elim (fun h => ⟨?_, ?_⟩) (fun h => ⟨?_, ?_⟩), h5.elim (fun h => ⟨?_, ?_⟩) (fun h => ⟨?_, ?_⟩)⟩
          · exact c 0 (by omega) h 0 (by decide) _ (by rw [key _ (by decide)]; rfl)
          · exact c 0 (by omega) h 5 (by decide) _ (by rw [key _ (by decide)]; rfl)
          · exact c 2 (by omega) h 7 (by decide) _ (by rw [key _ (by decide)]; rfl)
          · exact c 2 (by omega) h 10 (by decide) _ (by rw [key _ (by decide)]; rfl)
          · exact c 1 (by omega) h 1 (by decide) _ (by rw [key _ (by decide)]; rfl)
          · exact c 1 (by omega) h 4 (by decide) _ (by rw [key _ (by decide)]; rfl)
          · exact c 3 (by omega) h 6 (by decide) _ (by rw [key _ (by decide)]; rfl)
          · exact c 3 (by omega) h 11 (by decide) _ (by rw [key _ (by decide)]; rfl)
        · refine ⟨h5.elim (fun h => ⟨?_, ?_⟩) (fun h => ⟨?_, ?_⟩), h4.elim (fun h => ⟨?_, ?_⟩) (fun h => ⟨?_, ?_⟩)⟩
          · exact c 1 (by omega) h 1 (by decide) _ (by rw [key _ (by decide)]; rfl)
          · exact c 1 (by omega) h 6 (by decide) _ (by rw [key _ (by decide)]; rfl)
          · exact c 3 (by omega) h 4 (by decide) _ (by rw [key _ (by decide)]; rfl)
          · exact c 3 (by omega) h 11 (by decide) _ (by rw [key _ (by decide)]; rfl)
          · exact c 0 (by omega) h 7 (by decide) _ (by rw [key _ (by decide)]; rfl)
          · exact c 0 (by omega) h 8 (by decide) _ (by rw [key _ (by decide)]; rfl)
          · exact c 2 (by omega) h 2 (by decide) _ (by rw [key _ (by decide)]; rfl)
          · exact c 2 (by omega) h 5 (by decide) _ (by rw [key _ (by decide)]; rfl)
      rcases hx with rfl | rfl | rfl | rfl
      · exact h6.1.1
      · exact h6.2.1
      · exact h6.2.2
      · exact h6.1.2
  · rw [hl]; exact visits_insert hV (by omega)
  · have : (extra u).length = 2 := by cases u <;> rfl
    simp only [List.length_append, List.length_map, this, h1, hl]
  · rw [hl, hm]; exact faces_perm u _ _ (hm ▸ h2)
  · intro f hf'
    rcases List.mem_append.mp hf' with hf' | hf'
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
      exact face_round (h3 g hg)
    · exact extra_round f hf'
end

end Insert
end KnotCert
