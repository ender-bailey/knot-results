import KnotCert.Template

/-!
# Moves on a diagram with a gap

`openMove R m` makes the move `m` on the crossings `R`, and says how the edges of all further
crossings are renamed.
-/

namespace KnotCert

def swapIn (new old : Nat) (e : Nat) : Nat := if e == old then new else e

def openMove (R : Diagram) : Move → Option (Diagram × (Nat → Nat))
  | .r1 i r =>
    match R[i]? with
    | none => none
    | some c =>
      match rot c r with
      | (x, x', p, q) =>
        if r < 4 && x == x' && p != q then some (mapLabels (swapIn p q) (R.eraseIdx i), swapIn p q) else none
  | .r2 i r j s =>
    match R[i]?, R[j]? with
    | some c, some c' =>
      match rot c r, rot c' s with
      | (x, y, p, q), (y', x', q', p') =>
        if r < 4 && s < 4 && i != j && x == x' && y == y' && r % 2 != s % 2 && p != p' &&
            swapIn p p' q != swapIn p p' q' then
          some (mapLabels (swapIn (swapIn p p' q) (swapIn p p' q')) (mapLabels (swapIn p p')
              ((R.eraseIdx (max i j)).eraseIdx (min i j))),
            swapIn (swapIn p p' q) (swapIn p p' q') ∘ swapIn p p')
        else none
    | _, _ => none
  | .r3 i r j s k t =>
    if i < R.length && j < R.length && k < R.length then
      (applyMove R (.r3 i r j s k t)).map fun R' => (R', id)
    else none

theorem rename_eq (old new : Nat) (d : Diagram) : rename old new d = mapLabels (swapIn new old) d := rfl

theorem mapLabels_comp (f g : Nat → Nat) (d : Diagram) : mapLabels f (mapLabels g d) = mapLabels (f ∘ g) d := by
  simp [mapLabels, List.map_map, Function.comp_def]

theorem openMove_spec {R R' Z : Diagram} {m : Move} {f : Nat → Nat} (h : openMove R m = some (R', f)) :
    applyMove (R ++ Z) m = some (R' ++ mapLabels f Z) := by
  cases m with
  | r1 i r =>
    simp only [openMove] at h
    split at h
    · contradiction
    next c hc =>
    obtain ⟨⟨x, x', p, q⟩, hr⟩ : ∃ t, rot c r = t := ⟨_, rfl⟩
    simp only [hr] at h
    split at h
    · next hg =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hg
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hi : i < R.length := by
        rcases Nat.lt_or_ge i R.length with h | h
        · exact h
        · rw [List.getElem?_eq_none h] at hc; contradiction
      simp only [applyMove, List.getElem?_append_left hi, hc, Option.bind_eq_bind, Option.bind_some, hr, guard, hg,
        decide_true, beq_self_eq_true, Bool.and_self, if_true, Option.pure_def, join, beq_iff_eq, if_false]
      rw [List.eraseIdx_append_of_lt_length hi, rename_eq, mapLabels_append]
    · contradiction
  | r2 i r j s =>
    simp only [openMove] at h
    split at h
    · next c c' hc hc' =>
      obtain ⟨⟨x, y, p, q⟩, hr⟩ : ∃ t, rot c r = t := ⟨_, rfl⟩
      obtain ⟨⟨y', x', q', p'⟩, hs⟩ : ∃ t, rot c' s = t := ⟨_, rfl⟩
      simp only [hr, hs] at h
      split at h
      · next hg =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hg
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have lt : ∀ {i : Nat} {c : Crossing}, R[i]? = some c → i < R.length := by
          intro i c hc
          rcases Nat.lt_or_ge i R.length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at hc; contradiction
        have hi := lt hc; have hj := lt hc'
        obtain ⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩ := hg
        have hguard : (decide (r < 4) && decide (s < 4) && i != j && x == x' && y == y' && r % 2 != s % 2 && p != p') = true := by
          simp [g1, g2, g3, g4, g5, g6, g7]
        have e1 : (if q == p' then p else q) = swapIn p p' q := rfl
        have e2 : (if q' == p' then p else q') = swapIn p p' q' := rfl
        have e3 : (swapIn p p' q == swapIn p p' q') = false := by simpa using g8
        simp only [applyMove, List.getElem?_append_left hi, List.getElem?_append_left hj, hc, hc', Option.bind_eq_bind,
          Option.bind_some, hr, hs, guard, hguard, if_true, Option.pure_def, join, e1, e2, e3, Bool.false_eq_true,
          if_false]
        rw [List.eraseIdx_append_of_lt_length (by omega), List.eraseIdx_append_of_lt_length (by
          rw [List.length_eraseIdx]; split <;> omega)]
        simp only [rename_eq, mapLabels_append, mapLabels_comp]
      · contradiction
    · contradiction
  | r3 i r j s k t =>
    simp only [openMove] at h
    split at h
    · next hg =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨⟨hi, hj⟩, hk⟩ := hg
      cases hm : applyMove R (.r3 i r j s k t) with
      | none => simp [hm] at h
      | some e =>
        simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hz : mapLabels id Z = Z := mapLabels_id fun _ _ => rfl
        obtain ⟨c₁, c₂, c₃, x, y, z, a, a', b, b', c, c', h1, h2, h3, h4, h5, h6, g1, g2, g3, g4, g5, g6, g7, rfl⟩ :=
          inv_r3 hm
        have g7' : (!(r % 2 == s % 2 && s % 2 == t % 2)) = true := by simp; omega
        have g1' : (decide (r < 4) && decide (s < 4) && decide (t < 4) && i != j && j != k && i != k) = true := by
          simp [g1, g2, g3, g4, g5, g6]
        simp only [applyMove, List.getElem?_append_left hi, List.getElem?_append_left hj, List.getElem?_append_left hk,
          h1, h2, h3, h4, h5, h6, Option.bind_eq_bind, Option.bind_some, guard, g1', g7', if_true, Option.pure_def,
          beq_self_eq_true, Bool.and_self, hz]
        rw [List.set_append_left _ _ (by omega), List.set_append_left _ _ (by simpa using hj),
          List.set_append_left _ _ (by simpa using hk)]
    · contradiction

/-- Edges that do not occur in `R` keep their names. -/
theorem openMove_far {R R' : Diagram} {m : Move} {f : Nat → Nat} (h : openMove R m = some (R', f)) {M : Nat}
    (hR : ∀ x ∈ labels R, x < M) : ∀ x, M ≤ x → f x = x := by
  have mem : ∀ {i : Nat} {c : Crossing} {r x y p q : Nat}, R[i]? = some c → rot c r = (x, y, p, q) →
      x < M ∧ y < M ∧ p < M ∧ q < M := by
    intro i c r
    have key : ∀ (r : Nat) (c : Crossing), (∀ z ∈ labels [c], z < M) → ∀ z ∈ labels [rot c r], z < M := by
      intro r
      induction r with
      | zero => exact fun c h => h
      | succ r ih =>
        intro c h
        obtain ⟨a, b, c, d⟩ := c
        refine ih _ fun z hz => h z ?_
        simp only [labels, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz ⊢
        omega
    intro x y p q hc hr
    have := key r c fun z hz => hR z (by
      simp only [labels, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hz
      exact List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, hz⟩)
    rw [hr] at this
    simpa [labels] using this
  have hswap : ∀ {p q x : Nat}, q < M → M ≤ x → swapIn p q x = x := by
    intro p q x hq hx; simp only [swapIn, beq_iff_eq]; rw [if_neg (by omega)]
  intro n hn
  cases m with
  | r1 i r =>
    simp only [openMove] at h
    split at h
    · contradiction
    next c hc =>
    obtain ⟨⟨x, x', p, q⟩, hr⟩ : ∃ t, rot c r = t := ⟨_, rfl⟩
    simp only [hr] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact hswap (mem hc hr).2.2.2 hn
    · contradiction
  | r2 i r j s =>
    simp only [openMove] at h
    split at h
    · next c c' hc hc' =>
      obtain ⟨⟨x, y, p, q⟩, hr⟩ : ∃ t, rot c r = t := ⟨_, rfl⟩
      obtain ⟨⟨y', x', q', p'⟩, hs⟩ : ∃ t, rot c' s = t := ⟨_, rfl⟩
      simp only [hr, hs] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        have h1 := mem hc hr; have h2 := mem hc' hs
        rw [← h.2]
        show swapIn _ _ (swapIn p p' n) = n
        rw [hswap h2.2.2.2 hn]
        refine hswap ?_ hn
        simp only [swapIn]; split <;> omega
      · contradiction
    · contradiction
  | r3 i r j s k t =>
    simp only [openMove] at h
    split at h
    · cases hm : applyMove R (.r3 i r j s k t) with
      | none => simp [hm] at h
      | some e =>
        simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.2]; rfl
    · contradiction

theorem openMove_lt {R R' : Diagram} {i r j s : Nat} {f : Nat → Nat} (h : openMove R (.r2 i r j s) = some (R', f)) :
    i < R.length ∧ j < R.length ∧ i ≠ j := by
  have lt : ∀ {i : Nat} {c : Crossing}, R[i]? = some c → i < R.length := by
    intro i c hc
    rcases Nat.lt_or_ge i R.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hc; contradiction
  simp only [openMove] at h
  split at h
  · next c c' hc hc' =>
    refine ⟨lt hc, lt hc', ?_⟩
    split at h
    · next hg => simp only [Bool.and_eq_true, bne_iff_ne] at hg; exact hg.1.1.1.1.1.2
    · contradiction
  · contradiction

/-- The template move: the same crossings outside the row, and its ends renamed. -/
def Temp.moves (T T' : Temp) (m : Move) : Bool :=
  match openMove T.rest m with
  | none => false
  | some (R', f) => R' == T'.rest && f T.l == T'.l && f T.h == T'.h && f T.r == T'.r && f T.t == T'.t

theorem Temp.moves_fill {T T' : Temp} {m : Move} (h : T.moves T' m = true) {M : Nat} (hM : T.below M = true)
    {u : Bool} {ls : List Pair} (hls : NewPairs M ls) : applyMove (T.fill u ls) m = some (T'.fill u ls) := by
  simp only [Temp.moves] at h
  split at h
  · contradiction
  next R' f hm =>
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have e : ls.map (onPair f) = ls := flat_inj (by
    rw [flat_map]
    have := List.map_congr_left (g := id) (l := flat ls) fun x hx =>
      openMove_far hm (Temp.below_iff.mp hM).1 x (hls.2 x hx)
    rwa [List.map_id] at this)
  rw [Temp.fill, openMove_spec hm, row_map, h1, h2, h3, h4, h5, e]; rfl

/-! ## The check that a diagram does not fall apart -/

theorem paint_len : ∀ {d : Diagram} {bits : Bits}, bits.length = d.length → (paint d bits).length = d.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (_, _, _, _) :: d, (_, _, _) :: bits, h => by simp only [paint, List.length_cons]; rw [paint_len (by simpa using h)]

theorem edge_left {R Z : Diagram} {s : Nat} (h : s / 4 < R.length) : edge (R ++ Z) s = edge R s :=
  Insert.edge_same rfl (by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h])

theorem paint_fixed {M : Nat} : ∀ {d : Diagram} {bits : Bits}, (∀ x ∈ labels d, x < M) →
    ∀ C ∈ paint d bits, ∀ f : Nat → Nat, (∀ x < M, f x = x) → C.map f = C
  | [], _, _, C, hC, _, _ => by simp [paint] at hC
  | _ :: _, [], _, C, hC, _, _ => by simp [paint] at hC
  | (a, b, c, e) :: d, (w, o, p) :: bits, h, C, hC, f, hf => by
    simp only [labels_cons, List.mem_cons, forall_eq_or_imp] at h
    simp only [paint, List.mem_cons] at hC
    rcases hC with rfl | hC
    · simp only [Coloured.map, hf a h.1, hf b h.2.1, hf c h.2.2.1, hf e h.2.2.2.1]
    · exact paint_fixed h.2.2.2.2 C hC f hf

/-- What the certificate has to show about one template: a layout for the shortest row. -/
def Temp.ok (T : Temp) (u : Bool) (M : Nat) (ls0 : List Pair) (L : Layout) : Bool :=
  quick (T.fill u ls0) L && T.below M

theorem Temp.fits {T : Temp} {u : Bool} {M : Nat} {ls0 : List Pair} {L : Layout} (h : T.ok u M ls0 L = true)
    (h0 : NewPairs M ls0) {ls : List Pair} (hls : NewPairs M ls) (hp : Same2 ls0.length ls.length) :
    ∃ L' : Layout, L'.fits (T.fill u ls) = true := by
  simp only [Temp.ok, Bool.and_eq_true] at h
  obtain ⟨bx, b, bz0, _, _, H⟩ := Temp.all h.1 h.2 h0
  obtain ⟨bz, G, _⟩ := H ls hls hp
  obtain ⟨L', _, h'⟩ := G.fits
  exact ⟨L', h'⟩

theorem Temp.together {T T' : Temp} {u : Bool} {M : Nat} {ls0 : List Pair} {L : Layout} {m : Move} {path : List Nat}
    (h : T.ok u M ls0 L = true) (hm : T.moves T' m = true) (hk : keepsTogether (T.fill u ls0) L path m = true)
    (h0 : NewPairs M ls0) {ls : List Pair} (hls : NewPairs M ls) (hp : Same2 ls0.length ls.length) :
    ∃ (L' : Layout) (path' : List Nat), L'.fits (T.fill u ls) = true ∧ keepsTogether (T.fill u ls) L' path' m = true := by
  have hfit := Temp.fits h h0 hls hp
  simp only [Temp.ok, Bool.and_eq_true] at h
  cases m with
  | r1 => obtain ⟨L', h'⟩ := hfit; exact ⟨L', [], h', rfl⟩
  | r3 => obtain ⟨L', h'⟩ := hfit; exact ⟨L', [], h', rfl⟩
  | r2 i r j s =>
    clear hfit
    obtain ⟨bx, b, bz0, e1, e2, H⟩ := Temp.all h.1 h.2 h0
    obtain ⟨bz, G, Lk, _⟩ := H ls hls hp
    obtain ⟨L', e3, h'⟩ := G.fits
    have hR := (Temp.below_iff.mp h.2).1
    obtain ⟨hi, hj, hij⟩ : i < T.rest.length ∧ j < T.rest.length ∧ i ≠ j := by
      simp only [Temp.moves] at hm
      split at hm
      · contradiction
      · next h => exact openMove_lt h
    have hP : (paint T.rest bx).length = T.rest.length := paint_len e2
    simp only [keepsTogether, e1, Temp.fill, paint_append _ _ _ _ e2] at hk
    rw [List.getElem?_append_left (by omega)] at hk
    split at hk
    · contradiction
    next C hC =>
    rw [List.eraseIdx_append_of_lt_length (by omega), List.eraseIdx_append_of_lt_length (by
      rw [List.length_eraseIdx]; split <;> omega), edge_left (by omega), edge_left (by omega)] at hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
    have hx : ∀ k, k < 4 → edge T.rest (4 * i + k) < M := fun k hk => hR _ (edge_mem (by omega))
    have := Lk (((paint T.rest bx).eraseIdx (max i j)).eraseIdx (min i j)) _ _ _
      (fun C hC => paint_fixed hR C (List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx hC)))
      (hx _ (Nat.mod_lt _ (by omega))) (hx _ (Nat.mod_lt _ (by omega))) (linked_of_path hk1 hk2 hk3)
    obtain ⟨path', p1, p2, p3⟩ := this.path
    refine ⟨L', path', h', ?_⟩
    simp only [keepsTogether, e3, Temp.fill, paint_append _ _ _ _ e2]
    rw [List.getElem?_append_left (by omega), hC]
    simp only
    rw [List.eraseIdx_append_of_lt_length (by omega), List.eraseIdx_append_of_lt_length (by
      rw [List.length_eraseIdx]; split <;> omega), edge_left (by omega), edge_left (by omega)]
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨p1, p2⟩, p3⟩

theorem Temp.step {T T' : Temp} {u : Bool} {M : Nat} {ls0 : List Pair} {L L' : Layout} {m : Move} {path : List Nat}
    (h : T.ok u M ls0 L = true) (h' : T'.ok u M ls0 L' = true) (hm : T.moves T' m = true)
    (hk : keepsTogether (T.fill u ls0) L path m = true)
    (h0 : NewPairs M ls0) {ls : List Pair} (hls : NewPairs M ls) (hp : Same2 ls0.length ls.length) :
    Equivalent (T.fill u ls) (T'.fill u ls) := by
  obtain ⟨L₁, path', h1, h2⟩ := Temp.together h hm hk h0 hls hp
  obtain ⟨L₂, h3⟩ := Temp.fits h' h0 hls hp
  simp only [Temp.ok, Bool.and_eq_true] at h
  exact .move m L₁ L₂ path' h1 h3 h2 (Temp.moves_fill hm h.2 hls)

end KnotCert
