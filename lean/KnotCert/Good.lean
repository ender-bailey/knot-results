import KnotCert.Bound

/-!
# Knot diagrams with a layout, as a proposition

`Good d bits` says the same as `Layout.fits`, for some walk and some faces, in a form that
is easier to reason about when `d` is not a fixed list. `Good.fits` turns it back into a layout.
-/

namespace KnotCert

abbrev Bits := List (Bool × Bool × Bool)

/-- The walk passes both strands of every crossing. -/
def Visits (n : Nat) (W : List Nat) : Prop :=
  ∀ i < n, (4 * i ∈ W ∨ 4 * i + 2 ∈ W) ∧ (4 * i + 1 ∈ W ∨ 4 * i + 3 ∈ W)

structure Good (d : Diagram) (bits : Bits) : Prop where
  len : bits.length = d.length
  walks : ∃ E W, (allEnds (paint d bits)).Perm (both E) ∧ (E.map (·.1)).Nodup ∧
    (∀ h ∈ E, h.1 ∈ W.map (edge d)) ∧ follows d W = true ∧ Visits d.length W
  faces : ∃ F : List (List Nat), F.length = d.length + 2 ∧
    F.flatten.Perm (List.range (4 * d.length)) ∧ ∀ f ∈ F, goesRound d (f.headD 0) f = true

theorem opposite_opposite (h : End) : opposite (opposite h) = h := by
  obtain ⟨a, b, c⟩ := h; simp [opposite]

theorem opposite_ne (h : End) : opposite h ≠ h := by
  obtain ⟨a, b, c⟩ := h; cases b <;> simp [opposite]

theorem both_perm {E E' : List End} (h : E.Perm E') : (both E).Perm (both E') := h.flatMap_right _

theorem pairUp_complete : ∀ (n : Nat) (H E : List End), H.length ≤ n → H.Perm (both E) →
    ∃ E', pairUp n H = some E' ∧ (E'.map (·.1)).Perm (E.map (·.1))
  | n, [], E, _, hp => by
    cases E with
    | nil => exact ⟨[], by simp [pairUp], .refl _⟩
    | cons x E => have := hp.length_eq; simp [both] at this
  | 0, x :: H, E, hn, _ => by simp at hn
  | n + 1, x :: H, E, hn, hp => by
    have hx : x ∈ both E := hp.mem_iff.mp (by simp)
    simp only [both, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have p1 : (both E).Perm (x :: opposite x :: both (E.erase y)) := by
      refine (both_perm (List.perm_cons_erase hy)).trans ?_
      show (y :: opposite y :: both (E.erase y)).Perm _
      rcases hxy with rfl | rfl
      · exact .refl _
      · rw [opposite_opposite]; exact .swap _ _ _
    have p2 : H.Perm (opposite x :: both (E.erase y)) := (hp.trans p1).cons_inv
    have hm : opposite x ∈ H := p2.mem_iff.mpr (by simp)
    have p3 : (H.erase (opposite x)).Perm (both (E.erase y)) :=
      ((List.perm_cons_erase hm).symm.trans p2).cons_inv
    obtain ⟨E', h1, h2⟩ := pairUp_complete n (H.erase (opposite x)) (E.erase y)
      (by have := List.length_erase_of_mem hm; simp at hn; omega) p3
    refine ⟨x :: E', by simp [pairUp, hm, h1], ?_⟩
    have p4 : (E.map (·.1)).Perm (y.1 :: (E.erase y).map (·.1)) :=
      (List.perm_cons_erase hy).map (·.1)
    have hx1 : x.1 = y.1 := by rcases hxy with rfl | rfl <;> rfl
    simp only [List.map_cons, hx1]
    exact (h2.cons _).trans p4.symm

theorem nodup_distinct : ∀ (L : List Nat), L.Nodup → distinct L = true
  | [], _ => rfl
  | x :: L, h => by
    have := List.nodup_cons.mp h
    simp [distinct, this.1, nodup_distinct L this.2]

theorem bitSum_append (A B : List Nat) : bitSum (A ++ B) = bitSum A + bitSum B := by
  induction A with
  | nil => simp [bitSum]
  | cons _ _ ih => simp only [List.cons_append, bitSum, ih]; omega

theorem bitSum_perm {A B : List Nat} (h : A.Perm B) : bitSum A = bitSum B := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [bitSum, ih]
  | swap => simp only [bitSum]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem bitSum_range (n : Nat) : bitSum (List.range n) + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, bitSum_append]; simp only [bitSum, Nat.pow_succ]; omega

theorem Good.fits {d : Diagram} {bits : Bits} (h : Good d bits) :
    ∃ L : Layout, L.bits = bits ∧ L.fits d = true := by
  obtain ⟨E, W, hp, hn, hw, hf, _⟩ := h.walks
  obtain ⟨F, h1, h2, h3⟩ := h.faces
  obtain ⟨E', h4, h5⟩ := pairUp_complete _ _ E (Nat.le_refl _) hp
  refine ⟨⟨bits, W, F⟩, rfl, ?_⟩
  simp only [Layout.fits, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨h.len, ?_⟩, hf⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · have : pairUp ((paint d bits).flatMap Coloured.ends).length
      ((paint d bits).flatMap Coloured.ends) = some E' := h4
    rw [this]
    simp only [Bool.and_eq_true]
    refine ⟨nodup_distinct _ (h5.nodup_iff.mpr hn), ?_⟩
    simp only [List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]
    intro x hx
    have : x.1 ∈ E.map (·.1) := h5.mem_iff.mp (List.mem_map_of_mem hx)
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp this
    rw [← hyx]; exact hw y hy
  · simp only [List.all_eq_true]; exact h3
  · simp [h1]
  · have := h2.length_eq; simpa using this
  · rw [bitSum_perm h2]; exact bitSum_range _

/-- What Lean computes for a fixed diagram. -/
def goodCheck (d : Diagram) (L : Layout) : Bool :=
  L.fits d && !d.isEmpty && L.faces.flatten.isPerm (List.range (4 * d.length)) &&
    (List.range d.length).all fun i => (L.walk.contains (4 * i) || L.walk.contains (4 * i + 2)) &&
      (L.walk.contains (4 * i + 1) || L.walk.contains (4 * i + 3))

theorem good_of_check {d : Diagram} {L : Layout} (h : goodCheck d L = true) : Good d L.bits := by
  simp only [goodCheck, Bool.and_eq_true, List.isPerm_iff, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h, hne⟩, hF⟩, hV⟩ := h
  simp only [Layout.fits, Bool.and_eq_true, beq_iff_eq, hne, Bool.false_or] at h
  obtain ⟨⟨⟨⟨⟨⟨hlen, hpair⟩, hwalk⟩, hface⟩, hcount⟩, _⟩, _⟩ := h
  split at hpair
  · contradiction
  next E hE =>
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hpair
  exact ⟨hlen, ⟨E, L.walk, pairUp_perm _ _ _ hE, distinct_nodup _ hpair.1, hpair.2, hwalk, fun i hi => by
      have := List.all_eq_true.mp hV i (List.mem_range.mpr hi)
      simpa using this⟩,
    ⟨L.faces, hcount, hF, by simpa only [List.all_eq_true] using hface⟩⟩

/-! ## Renaming edges -/

theorem edge_map (f : Nat → Nat) {d : Diagram} {s : Nat} (h : s / 4 < d.length) :
    edge (mapLabels f d) s = f (edge d s) := by
  have h' : s / 4 < (mapLabels f d).length := by simpa [mapLabels] using h
  simp only [edge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h',
    Option.getD_some]
  simp only [mapLabels, List.getElem_map]
  obtain ⟨a, b, c, e⟩ := d[s / 4]
  have : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases this with h | h | h | h <;> simp only [h]

theorem edge_mem {d : Diagram} {s : Nat} (h : s / 4 < d.length) : edge d s ∈ labels d := by
  simp only [edge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some, labels,
    List.mem_flatMap]
  refine ⟨d[s / 4], List.getElem_mem h, ?_⟩
  obtain ⟨a, b, c, e⟩ := d[s / 4]
  have : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases this with h | h | h | h <;> simp only [h] <;> simp

theorem round_div (s k : Nat) : round s k / 4 = s / 4 := by simp only [round]; omega

theorem follows_lt {d : Diagram} : ∀ {W : List Nat}, follows d W = true → ∀ s ∈ W, s / 4 < d.length
  | [], _, s, hs => by simp at hs
  | [x], h, s, hs => by simp at hs; subst hs; simpa [follows] using h
  | x :: y :: W, h, s, hs => by
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.1.1
    · exact follows_lt h.2 s hs

theorem follows_map (f : Nat → Nat) {d : Diagram} : ∀ {W : List Nat}, follows d W = true →
    follows (mapLabels f d) W = true
  | [], _ => rfl
  | [x], h => by simpa [follows, mapLabels] using h
  | x :: y :: W, h => by
    have hy := follows_lt h y (by simp)
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
    refine ⟨⟨by simpa [mapLabels] using h.1.1, ?_⟩, follows_map f h.2⟩
    rw [edge_map f (by rw [round_div]; exact h.1.1), edge_map f hy, h.1.2]

theorem goesRound_map (f : Nat → Nat) {d : Diagram} {x : Nat} (hx : x / 4 < d.length) :
    ∀ {W : List Nat}, (∀ s ∈ W, s / 4 < d.length) → goesRound d x W = true →
    goesRound (mapLabels f d) x W = true
  | [], _, h => by simp [goesRound] at h
  | [s], hW, h => by
    simp only [goesRound, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rw [edge_map f (by rw [round_div]; exact hW s (by simp)), edge_map f hx, h.1]; exact ⟨rfl, h.2⟩
  | s :: t :: W, hW, h => by
    simp only [goesRound, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rw [edge_map f (by rw [round_div]; exact hW s (by simp)), edge_map f (hW t (by simp)), h.1.1]
    exact ⟨⟨rfl, h.1.2⟩, goesRound_map f hx (fun u hu => hW u (by simp [hu])) h.2⟩

theorem paint_map (f : Nat → Nat) : ∀ (d : Diagram) (bits : Bits),
    paint (mapLabels f d) bits = (paint d bits).map (·.map f)
  | [], _ => by simp [mapLabels, paint]
  | _ :: _, [] => by simp [mapLabels, paint]
  | (a, b, c, e) :: d, (w, o, p) :: bits => by
    have := paint_map f d bits
    simp only [mapLabels, List.map_cons, paint] at this ⊢
    rw [this]; rfl

theorem allEnds_map (f : Nat → Nat) (A : List Coloured) :
    allEnds (A.map (·.map f)) = (allEnds A).map fun h => (f h.1, h.2) := by
  induction A with
  | nil => rfl
  | cons C A ih => simp only [allEnds, List.map_cons, List.flatMap_cons, List.map_append] at *; rw [ih]; rfl

theorem both_map (f : Nat → Nat) (E : List End) :
    (both E).map (fun h => (f h.1, h.2)) = both (E.map fun h => (f h.1, h.2)) := by
  induction E with
  | nil => rfl
  | cons h E ih => simp only [both, List.flatMap_cons, List.map_append, List.map_cons] at *; rw [ih]; rfl

theorem flatten_lt {F : List (List Nat)} {n : Nat} (h : F.flatten.Perm (List.range (4 * n)))
    {f : List Nat} (hf : f ∈ F) {s : Nat} (hs : s ∈ f) : s / 4 < n := by
  have : s ∈ List.range (4 * n) := h.mem_iff.mp (List.mem_flatten.mpr ⟨f, hf, hs⟩)
  have := List.mem_range.mp this; omega

theorem Good.map {d : Diagram} {bits : Bits} (h : Good d bits) (f : Nat → Nat)
    (hf : ∀ x ∈ labels d, ∀ y ∈ labels d, f x = f y → x = y) : Good (mapLabels f d) bits := by
  obtain ⟨E, W, hp, hn, hw, hF, hV⟩ := h.walks
  obtain ⟨F, h1, h2, h3⟩ := h.faces
  have hl : (mapLabels f d).length = d.length := by simp [mapLabels]
  refine ⟨by rw [hl]; exact h.len, ⟨E.map fun h => (f h.1, h.2), W, ?_, ?_, ?_, follows_map f hF, by rw [hl]; exact hV⟩,
    ⟨F, by rw [hl]; exact h1, by rw [hl]; exact h2, fun g hg => ?_⟩⟩
  · rw [paint_map, allEnds_map, ← both_map]; exact hp.map _
  · have hE : ∀ x ∈ E, x.1 ∈ labels d := fun x hx => by
      obtain ⟨s, hs, hsx⟩ := List.mem_map.mp (hw x hx)
      rw [← hsx]; exact edge_mem (follows_lt hF s hs)
    have : (E.map fun h => (f h.1, h.2)).map (·.1) = (E.map (·.1)).map f := by simp [List.map_map]
    rw [this]
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ hn)
    intro x y hx hy hne he
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    exact hne (hf _ (hE x' hx') _ (hE y' hy') he)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨s, hs, hsx⟩ := List.mem_map.mp (hw y hy)
    exact List.mem_map.mpr ⟨s, hs, by rw [edge_map f (follows_lt hF s hs), hsx]⟩
  · have hg3 := h3 g hg
    cases g with
    | nil => simp [goesRound] at hg3
    | cons x g => exact goesRound_map f (flatten_lt h2 hg (by simp)) (fun s hs => flatten_lt h2 hg hs) hg3

end KnotCert
