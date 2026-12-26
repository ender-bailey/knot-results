import KnotCert.Conway

/-!
# Certificates for single diagrams, with the quick check

The same as `check` in `Basic.lean`, but Lean finds the layouts.
-/

namespace KnotCert

inductive Plainstep
  | move (m : Move)
  /-- Go to `e`, from which `m` leads back to the current diagram. -/
  | undo (m : Move) (e : Diagram)
  | relabel (w : List (Nat × Nat)) (e : Diagram)
  | change (i : Nat)

def flatOk (d : Diagram) : Bool := d.isEmpty || quick d (findLayout d)

def stays (d : Diagram) (m : Move) : Bool :=
  match m with
  | .r2 .. => keepsTogether d (findLayout d) (findPath d m) m
  | _ => true

/-- The steps lead from `d` with `n` changes to spare to `f` with `k` to spare. -/
def undoes : Diagram → List Plainstep → Nat → Diagram → Nat → Bool
  | d, [], n, f, k => decide (d = f) && n == k
  | d, .move m :: rest, n, f, k =>
    match applyMove d m with
    | some e => flatOk e && stays d m && undoes e rest n f k
    | none => false
  | d, .undo m e :: rest, n, f, k =>
    flatOk e && stays e m && decide (applyMove e m = some d) && undoes e rest n f k
  | d, .relabel w e :: rest, n, f, k => flatOk e && sameDiagram d e w && undoes e rest n f k
  | _, .change _ :: _, 0, _, _ => false
  | d, .change i :: rest, n + 1, f, k => flatOk (change d i) && undoes (change d i) rest n f k

theorem flat_fits {d : Diagram} (h : flatOk d = true) : ∃ L : Layout, L.fits d = true ∧
    ∀ m, stays d m = true → ∃ path, keepsTogether d L path m = true := by
  simp only [flatOk, Bool.or_eq_true, List.isEmpty_iff] at h
  rcases h with rfl | h
  · refine ⟨⟨[], [], []⟩, by decide, fun m hm => ?_⟩
    cases m with
    | r1 => exact ⟨[], rfl⟩
    | r3 => exact ⟨[], rfl⟩
    | r2 i r j s => simp [stays, keepsTogether, paint] at hm
  · obtain ⟨L, h1, h2⟩ := (good_of_quick h).fits
    refine ⟨L, h2, fun m hm => ?_⟩
    cases m with
    | r1 => exact ⟨[], rfl⟩
    | r3 => exact ⟨[], rfl⟩
    | r2 i r j s =>
      refine ⟨findPath d (.r2 i r j s), ?_⟩
      simpa only [stays, keepsTogether, h1] using hm

theorem undoes_sound : ∀ {c : List Plainstep} {d : Diagram} {n : Nat} {f : Diagram} {k : Nat},
    flatOk d = true → undoes d c n f k = true → Unknots f k → Unknots d n
  | [], d, n, f, k, _, h, hf => by
    simp only [undoes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hf
  | .move m :: rest, d, n, f, k, hd, h, hf => by
    unfold undoes at h
    split at h
    · next e he =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨L, l1, l2⟩ := flat_fits hd
      obtain ⟨L', l3, _⟩ := flat_fits h.1.1
      obtain ⟨path, l4⟩ := l2 m h.1.2
      exact .equivalent (.move m L L' path l1 l3 l4 he) (undoes_sound h.1.1 h.2 hf)
    · contradiction
  | .undo m e :: rest, d, n, f, k, hd, h, hf => by
    simp only [undoes, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨L, l1, _⟩ := flat_fits hd
    obtain ⟨L', l3, l2⟩ := flat_fits h.1.1.1
    obtain ⟨path, l4⟩ := l2 m h.1.1.2
    exact .equivalent (.symm (.move m L' L path l3 l1 l4 h.1.2)) (undoes_sound h.1.1.1 h.2 hf)
  | .relabel w e :: rest, d, n, f, k, _, h, hf => by
    simp only [undoes, Bool.and_eq_true] at h
    exact .equivalent (.relabel w h.1.2) (undoes_sound h.1.1 h.2 hf)
  | .change i :: rest, d, 0, _, _, _, h, _ => by simp [undoes] at h
  | .change i :: rest, d, n + 1, f, k, _, h, hf => by
    simp only [undoes, Bool.and_eq_true] at h
    exact .change i (undoes_sound h.1 h.2 hf)

/-! ## Helpers for whole families -/

/-- The names inside the row do not matter. -/
theorem Temp.renamed {T : Temp} {M : Nat} (hM : T.below M = true) (u : Bool) {ls ls' : List Pair}
    (h : NewPairs M ls) (h' : NewPairs M ls') (hl : ls.length = ls'.length) :
    Equivalent (T.fill u ls) (T.fill u ls') := by
  obtain ⟨hR, h1, h2, h3, h4⟩ := Temp.below_iff.mp hM
  have hfix : ∀ x < M, names (flat ls) (flat ls') x = x := fun x hx => names_out fun hm => by
    have := h.2 x hm; omega
  have e : mapLabels (names (flat ls) (flat ls')) (T.fill u ls) = T.fill u ls' := by
    rw [Temp.map_fill, mapLabels_id fun x hx => hfix x (hR x hx), hfix _ h1, hfix _ h2, hfix _ h3, hfix _ h4,
      map_names h.1 hl]; rfl
  rw [← e]
  refine equiv_map (names_inj h'.1 (by rw [flat_length, flat_length, hl]) fun x hx hx' hm => ?_)
  have := h'.2 x hm
  simp only [Temp.fill, labels_append, List.mem_append, mem_row] at hx
  rcases hx with hx | hx | hx | hx | hx | hx
  · have := hR x hx; omega
  · omega
  · omega
  · omega
  · omega
  · exact hx' hx

/-- A crossing at the left end joins the row. -/
theorem absorb_left (R : Diagram) (u : Bool) (l h r t p q : Nat) (ls : List Pair) :
    Equivalent (Temp.fill ⟨R, l, h, r, t⟩ u ((p, q) :: ls)) (Temp.fill ⟨col u l p q h :: R, p, q, r, t⟩ u ls) :=
  equiv_perm List.perm_middle

/-- A crossing at the right end joins the row. -/
theorem absorb_right (R : Diagram) (u : Bool) (l h r t p q : Nat) (ls : List Pair) :
    Equivalent (Temp.fill ⟨R, l, h, r, t⟩ u (ls ++ [(p, q)])) (Temp.fill ⟨col u p r t q :: R, l, h, p, q⟩ u ls) := by
  refine equiv_perm ?_
  simp only [Temp.fill, row_append, row, List.cons_append]
  rw [← List.append_assoc]
  exact List.perm_append_comm

theorem NewPairs.snoc {M M' p q : Nat} {ls : List Pair} (h : NewPairs M ls) (hM : M' ≤ p ∧ M' ≤ q ∧ p < M ∧ q < M ∧ p ≠ q) :
    NewPairs M' (ls ++ [(p, q)]) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hM
  constructor
  · rw [flat_append]
    refine List.nodup_append.mpr ⟨h.1, by simp [flat, h5], fun a ha b hb => ?_⟩
    have := h.2 a ha
    simp [flat] at hb; omega
  · intro x hx
    rw [flat_append] at hx
    rcases List.mem_append.mp hx with hx | hx
    · have := h.2 x hx; omega
    · simp [flat] at hx; omega

theorem NewPairs.cons {M M' p q : Nat} {ls : List Pair} (h : NewPairs M ls) (hM : M' ≤ p ∧ M' ≤ q ∧ p < M ∧ q < M ∧ p ≠ q) :
    NewPairs M' ((p, q) :: ls) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hM
  constructor
  · rw [flat_cons]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, h.1⟩⟩
    · rcases List.mem_cons.mp hm with hm | hm
      · exact h5 hm
      · have := h.2 _ hm; simp only at this; omega
    · have := h.2 _ hm; simp only at this; omega
  · intro x hx
    rw [flat_cons] at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact h1
    · exact h2
    · have := h.2 x hx; omega

/-- A row on its own, with its left ends joined and its right ends joined, is the round unknot. -/
theorem unrow {u : Bool} {l x M : Nat} {p0 : Pair}
    (h1 : quick (row u l l x x []) (findLayout (row u l l x x [])) = true)
    (h2 : quick (row u l l x x [p0]) (findLayout (row u l l x x [p0])) = true)
    (h3 : l < M ∧ x < M ∧ x ≠ l) (h0 : NewPairs M [p0]) {ls : List Pair} (hls : NewPairs M ls) :
    Unknots (Temp.fill ⟨[], l, l, x, x⟩ u ls) 0 := by
  obtain ⟨a, b, c⟩ := h3
  have t : ∀ {ls0 : List Pair}, quick (row u l l x x ls0) (findLayout (row u l l x x ls0)) = true →
      Tail [] u l l x M ls0 (findLayout (row u l l x x ls0)) := fun h =>
    ⟨h, by simp [labels], a, a, b, by simp [labels], c, c⟩
  have := kinks (L3 := ⟨[], [], []⟩) (t h1) (t h2) h0 (.inr rfl) (show Layout.fits _ [] = true by decide) _ ls x rfl
    (List.nodup_cons.mpr ⟨fun h => by have := hls.2 x h; omega, hls.1⟩) ⟨by simp [labels], c, c⟩ hls.2
  exact .equivalent this (.round 0)

theorem pair_new (M : Nat) : NewPairs M [(M, M + 1)] := between_new 1 M

theorem same_even {ls : List Pair} (h : ls.length % 2 = 0) : Same2 ([] : List Pair).length ls.length :=
  ⟨by simp, by simpa using h⟩

theorem same_odd {p : Pair} {ls : List Pair} (h : ls.length % 2 = 1) : Same2 [p].length ls.length :=
  ⟨by simp; omega, by simp; omega⟩

end KnotCert
