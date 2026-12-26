import KnotCert.Rows

/-!
# Diagrams with a row of any length

If a diagram with a row of one or two crossings is a planar knot diagram, so is the diagram with
any longer row of the same parity. The same holds for the paths that `keepsTogether` asks for.
-/

namespace KnotCert

abbrev Pair := Nat × Nat

def flat (ls : List Pair) : List Nat := ls.flatMap fun x => [x.1, x.2]

def onPair (f : Nat → Nat) (x : Pair) : Pair := (f x.1, f x.2)

theorem flat_cons (x : Pair) (ls : List Pair) : flat (x :: ls) = x.1 :: x.2 :: flat ls := rfl
theorem flat_append (A B : List Pair) : flat (A ++ B) = flat A ++ flat B := by simp [flat]
theorem flat_length (ls : List Pair) : (flat ls).length = 2 * ls.length := by
  induction ls with
  | nil => rfl
  | cons x ls ih => rw [flat_cons, List.length_cons, List.length_cons, List.length_cons, ih]; omega
theorem flat_map (f : Nat → Nat) (ls : List Pair) : flat (ls.map (onPair f)) = (flat ls).map f := by
  induction ls with
  | nil => rfl
  | cons x ls ih => rw [List.map_cons, flat_cons, ih, flat_cons]; rfl
theorem flat_inj : ∀ {A B : List Pair}, flat A = flat B → A = B
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [flat] at h
  | _ :: _, [], h => by simp [flat] at h
  | (a, b) :: A, (c, d) :: B, h => by
    rw [flat_cons, flat_cons] at h
    injection h with h1 h; injection h with h2 h
    simp only at h1 h2; rw [h1, h2, flat_inj h]

/-! ## Rows -/

theorem row_append (u : Bool) (p q r t : Nat) (B : List Pair) : ∀ (A : List Pair) (l h : Nat),
    row u l h r t (A ++ (p, q) :: B) = row u l h p q A ++ row u p q r t B
  | [], _, _ => rfl
  | (a, b) :: A, l, h => by simp only [List.cons_append, row, row_append u p q r t B A a b]

theorem row_length (u : Bool) (r t : Nat) : ∀ (ls : List Pair) (l h : Nat),
    (row u l h r t ls).length = ls.length + 1
  | [], _, _ => rfl
  | (a, b) :: ls, l, h => by simp only [row, List.length_cons, row_length u r t ls a b]

theorem row_ne (u : Bool) (l h r t : Nat) (ls : List Pair) : row u l h r t ls ≠ [] := by
  cases ls <;> simp [row]

theorem mapLabels_append (f : Nat → Nat) (A B : Diagram) :
    mapLabels f (A ++ B) = mapLabels f A ++ mapLabels f B := by simp [mapLabels]

theorem labels_append (A B : Diagram) : labels (A ++ B) = labels A ++ labels B := by simp [labels]

theorem col_map (f : Nat → Nat) (u : Bool) (a b c d : Nat) :
    mapLabels f [col u a b c d] = [col u (f a) (f b) (f c) (f d)] := by cases u <;> rfl

theorem row_map (f : Nat → Nat) (u : Bool) (r t : Nat) : ∀ (ls : List Pair) (l h : Nat),
    mapLabels f (row u l h r t ls) = row u (f l) (f h) (f r) (f t) (ls.map (onPair f))
  | [], _, _ => col_map ..
  | (a, b) :: ls, l, h => by
    have := row_map f u r t ls a b
    show mapLabels f ([col u l a b h] ++ row u a b r t ls) = _
    rw [mapLabels_append, col_map, this]; rfl

theorem mem_col {u : Bool} {a b c d x : Nat} : x ∈ labels [col u a b c d] ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
  cases u <;> simp [labels, col] <;> omega

theorem mem_row {u : Bool} {r t x : Nat} : ∀ {ls : List Pair} {l h : Nat},
    x ∈ labels (row u l h r t ls) ↔ x = l ∨ x = h ∨ x = r ∨ x = t ∨ x ∈ flat ls
  | [], l, h => by rw [row, mem_col]; simp only [flat, List.flatMap_nil, List.not_mem_nil, or_false]; omega
  | (a, b) :: ls, l, h => by
    show x ∈ labels ([col u l a b h] ++ row u a b r t ls) ↔ _
    rw [labels_append, List.mem_append, mem_col, mem_row, flat_cons]
    simp only [List.mem_cons]; by_cases hx : x ∈ flat ls <;> simp only [hx, or_true, or_false] <;> omega

/-! ## Naming edges -/

def names (A B : List Nat) (x : Nat) : Nat := if x ∈ A then B.getD (A.idxOf x) 0 else x

theorem names_out {A B : List Nat} {x : Nat} (h : x ∉ A) : names A B x = x := if_neg h

theorem names_map {A B : List Nat} (hA : A.Nodup) (hl : A.length = B.length) : A.map (names A B) = B := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  have h3 : i < A.length := by simpa using h1
  rw [List.getElem_map, names, if_pos (List.getElem_mem h3), hA.idxOf_getElem, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2]; rfl

theorem names_mem {A B : List Nat} (hl : A.length = B.length) {x : Nat} (h : x ∈ A) : names A B x ∈ B := by
  have := List.idxOf_lt_length_of_mem h
  rw [names, if_pos h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact List.getElem_mem _

theorem names_inj {A B : List Nat} (hB : B.Nodup) (hl : A.length = B.length) {S : List Nat}
    (hS : ∀ x ∈ S, x ∉ A → x ∉ B) : ∀ x ∈ S, ∀ y ∈ S, names A B x = names A B y → x = y := by
  intro x hx y hy he
  by_cases h1 : x ∈ A <;> by_cases h2 : y ∈ A
  · have a1 := List.idxOf_lt_length_of_mem h1
    have a2 := List.idxOf_lt_length_of_mem h2
    rw [names, names, if_pos h1, if_pos h2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at he
    have := (List.getElem_inj hB).mp (show B[A.idxOf x] = B[A.idxOf y] from he)
    rw [← List.getElem_idxOf a1, ← List.getElem_idxOf a2]; simp only [this]
  · rw [names_out h2] at he; exact absurd (he ▸ names_mem hl h1) (hS y hy h2)
  · rw [names_out h1] at he; exact absurd (he ▸ names_mem hl h2) (hS x hx h1)
  · rwa [names_out h1, names_out h2] at he

theorem mapLabels_id {f : Nat → Nat} {d : Diagram} (h : ∀ x ∈ labels d, f x = x) : mapLabels f d = d := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    obtain ⟨a, b, x, y⟩ := c
    simp only [labels_cons, List.mem_cons, forall_eq_or_imp] at h
    show (f a, f b, f x, f y) :: mapLabels f d = _
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2]

/-! ## Paths through corners -/

inductive Linked (c : List (Nat × Nat)) : Nat → Nat → Prop
  | refl (x) : Linked c x x
  | step {x y z} : ((x, y) ∈ c ∨ (y, x) ∈ c) → Linked c y z → Linked c x z

theorem Linked.trans {c} {x y z : Nat} (h : Linked c x y) (h' : Linked c y z) : Linked c x z := by
  induction h with
  | refl => exact h'
  | step h1 _ ih => exact .step h1 (ih h')

theorem Linked.symm {c} {x y : Nat} (h : Linked c x y) : Linked c y x := by
  induction h with
  | refl => exact .refl _
  | step h1 _ ih => exact ih.trans (.step h1.symm (.refl _))

theorem Linked.mono {c c'} (h : ∀ p ∈ c, Linked c' p.1 p.2) {x y : Nat} (h' : Linked c x y) : Linked c' x y := by
  induction h' with
  | refl => exact .refl _
  | step h1 _ ih =>
    rcases h1 with h1 | h1
    · exact (h _ h1).trans ih
    · exact (h _ h1).symm.trans ih

theorem Linked.map {c} (f : Nat → Nat) {x y : Nat} (h : Linked c x y) : Linked (c.map (onPair f)) (f x) (f y) := by
  induction h with
  | refl => exact .refl _
  | step h1 _ ih =>
    exact .step (h1.imp (fun h => List.mem_map.mpr ⟨_, h, rfl⟩) (fun h => List.mem_map.mpr ⟨_, h, rfl⟩)) ih

theorem Linked.path {c} {x y : Nat} (h : Linked c x y) :
    ∃ path, path.head? = some x ∧ path.getLast? = some y ∧ isPath c path = true := by
  induction h with
  | refl x => exact ⟨[x], rfl, rfl, rfl⟩
  | step h1 _ ih =>
    obtain ⟨path, h2, h3, h4⟩ := ih
    cases path with
    | nil => simp at h2
    | cons a path =>
      simp only [List.head?_cons, Option.some.injEq] at h2; subst h2
      refine ⟨_ :: a :: path, rfl, by rw [List.getLast?_cons_cons]; exact h3, ?_⟩
      simp only [isPath, Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq]
      exact ⟨h1, h4⟩

theorem linked_of_path {c} : ∀ {path : List Nat} {x y : Nat}, path.head? = some x → path.getLast? = some y →
    isPath c path = true → Linked c x y
  | [], _, _, h, _, _ => by simp at h
  | [a], x, y, h1, h2, _ => by simp at h1 h2; subst h1 h2; exact .refl _
  | a :: b :: path, x, y, h1, h2, h3 => by
    simp only [List.head?_cons, Option.some.injEq] at h1; subst h1
    simp only [isPath, Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h3
    exact .step h3.1 (linked_of_path rfl (by rwa [List.getLast?_cons_cons] at h2) h3.2)

theorem corners_append (w : Bool) (A B : List Coloured) : corners w (A ++ B) = corners w A ++ corners w B := by
  simp [corners]

theorem corners_map (w : Bool) (f : Nat → Nat) (A : List Coloured) :
    corners w (A.map (·.map f)) = (corners w A).map (onPair f) := by
  induction A with
  | nil => rfl
  | cons C A ih =>
    simp only [corners, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]; congr 1
    show (if (C.white == w) = true then _ else _) = _
    split <;> rfl

/-! ## Growing -/

/-- The bits of a row whose first crossing has bits `b`. -/
def rowBits (u : Bool) (b : Bool × Bool × Bool) (bz : Bits) : Bits := b :: nextBits u b :: b :: bz

theorem Good.grow {X Y : Diagram} {u : Bool} {l h r t : Nat} {ls : List Pair} {x y : Pair}
    {bx bz : Bits} {b : Bool × Bool × Bool}
    (H : Good (X ++ row u l h r t ls ++ Y) (bx ++ b :: bz)) (hb : bx.length = X.length)
    (hn : [x.1, x.2, y.1, y.2].Nodup)
    (hf : ∀ z ∈ [x.1, x.2, y.1, y.2], z ∉ labels (X ++ row u l h r t ls ++ Y)) :
    Good (X ++ row u l h r t (x :: y :: ls) ++ Y) (bx ++ rowBits u b bz) := by
  obtain ⟨p, q⟩ := x; obtain ⟨p', q'⟩ := y
  cases ls with
  | nil =>
    have := Good.insert (X := X) (Y := Y) (u := u) (l := l) (h := h) (r := r) (t := t) (p := p) (q := q) (p' := p')
      (q' := q') (by simpa [row] using H) hb hn (by simpa [row] using hf)
    rw [List.append_assoc]; exact this
  | cons z ls =>
    obtain ⟨m, n⟩ := z
    have := Good.insert (X := X) (Y := row u m n r t ls ++ Y) (u := u) (l := l) (h := h) (r := m) (t := n)
      (p := p) (q := q) (p' := p') (q' := q') (by simpa [row] using H) hb hn (by simpa [row] using hf)
    rw [List.append_assoc]; exact this

theorem paint_one (c : Crossing) (b : Bool × Bool × Bool) (bz : Bits) : paint [c] (b :: bz) = paint [c] [b] := by
  cases bz <;> rfl

theorem paint_three (c c' c'' : Crossing) (b b' b'' : Bool × Bool × Bool) (bz : Bits) :
    paint [c, c', c''] (b :: b' :: b'' :: bz) = paint [c, c', c''] [b, b', b''] := by
  cases bz <;> rfl

theorem linked_grow {P Q : List Coloured} {u w : Bool} {l h r t : Nat} {ls : List Pair} {x y : Pair}
    {bz : Bits} {b : Bool × Bool × Bool} {m n : Nat}
    (H : Linked (corners w (P ++ paint (row u l h r t ls) (b :: bz) ++ Q)) m n) :
    Linked (corners w (P ++ paint (row u l h r t (x :: y :: ls)) (rowBits u b bz) ++ Q)) m n := by
  obtain ⟨p, q⟩ := x; obtain ⟨p', q'⟩ := y
  obtain ⟨R, r', t', e1, e2⟩ : ∃ R r' t', paint (row u l h r t ls) (b :: bz) = paint [col u l r' t' h] [b] ++ R ∧
      paint (row u l h r t ((p, q) :: (p', q') :: ls)) (rowBits u b bz) =
        paint [col u l p q h, col u p p' q' q, col u p' r' t' q'] [b, nextBits u b, b] ++ R := by
    cases ls with
    | nil => exact ⟨[], r, t, by simp [row, paint_one], by simp [row, rowBits, paint_three]⟩
    | cons z ls => exact ⟨paint (row u z.1 z.2 r t ls) bz, z.1, z.2, rfl, rfl⟩
  rw [e1] at H; rw [e2]
  refine H.mono fun e he => ?_
  simp only [corners_append, List.append_assoc, List.mem_append] at he ⊢
  have sub : ∀ {c c' : List (Nat × Nat)} {a b : Nat}, (∀ e ∈ c, e ∈ c') → Linked c a b → Linked c' a b :=
    fun hs h => h.mono fun e he => .step (.inl (hs e he)) (.refl _)
  rcases he with he | he | he
  · exact .step (.inl (by simp [he])) (.refl _)
  · refine sub (c := corners w (paint [col u l p q h, col u p p' q' q, col u p' r' t' q'] [b, nextBits u b, b]))
      (fun e he => by simp [he]) ?_
    obtain ⟨b1, b2, b3⟩ := b
    cases u <;> cases b1 <;> cases w <;> simp [paint, col, corners, nextBits] at he ⊢ <;>
      rcases he with rfl | rfl <;> simp only
    all_goals first
      | (refine .step (.inl ?_) (.refl _); simp; done)
      | (refine .step (y := p) ?_ (.step (y := p') ?_ (.step ?_ (.refl _))) <;> simp <;> done)
      | (refine .step (y := p') ?_ (.step (y := p) ?_ (.step ?_ (.refl _))) <;> simp <;> done)
      | (refine .step (y := q) ?_ (.step (y := q') ?_ (.step ?_ (.refl _))) <;> simp <;> done)
      | (refine .step (y := q') ?_ (.step (y := q) ?_ (.step ?_ (.refl _))) <;> simp <;> done)
  · exact .step (.inl (by simp [he])) (.refl _)

end KnotCert
