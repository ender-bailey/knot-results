import KnotCert.Open

/-!
# One certificate for a whole family

`Temp.check` runs through a list of steps on a template. `Temp.check_sound` says that the
diagrams `T.fill u ls` can then be undone for all rows `ls` of the same parity.
-/

namespace KnotCert

/-! ## Undoing a row whose right ends are joined -/

/-- A row whose right ends are joined, with nothing yet known about the length. -/
structure Tail (R : Diagram) (u : Bool) (l h x0 M : Nat) (ls0 : List Pair) (L : Layout) : Prop where
  good : quick (R ++ row u l h x0 x0 ls0) L = true
  below : ∀ x ∈ labels R, x < M
  lM : l < M
  hM : h < M
  xM : x0 < M
  out : x0 ∉ labels R ∧ x0 ≠ l ∧ x0 ≠ h

theorem Tail.fits {R : Diagram} {u : Bool} {l h x0 M : Nat} {ls0 : List Pair} {L : Layout}
    (H : Tail R u l h x0 M ls0 L) (h0 : NewPairs M ls0) {ls : List Pair} (hp : Same2 ls0.length ls.length) {x : Nat}
    (hn : (x :: flat ls).Nodup) (hx : x ∉ labels R ∧ x ≠ l ∧ x ≠ h)
    (hls : ∀ y ∈ flat ls, M ≤ y) : ∃ L' : Layout, L'.fits (R ++ row u l h x x ls) = true := by
  have G := good_of_quick H.good
  obtain ⟨hle, hpar⟩ := hp
  obtain ⟨bx, b, bz0, e1, e2, _⟩ := split_bits (bits := L.bits) (n := R.length) (m := ls0.length)
    (by rw [G.len, List.length_append, row_length])
  rw [e1] at G
  let k := ls.length - ls0.length
  have hd : (ls.drop k).length = ls0.length := by simp [k]; omega
  have hsplit : ls.take k ++ ls.drop k = ls := List.take_append_drop _ _
  have hdM : ∀ y ∈ flat (ls.drop k), y ∈ flat ls := fun y hy => by
    rw [← hsplit, flat_append]; exact List.mem_append_right _ hy
  have htM : ∀ y ∈ flat (ls.take k), y ∈ flat ls := fun y hy => by
    rw [← hsplit, flat_append]; exact List.mem_append_left _ hy
  have hnl := (List.nodup_cons.mp hn).2
  have hnx := (List.nodup_cons.mp hn).1
  have hnd : (x :: flat (ls.drop k)).Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => hnx (hdM x h), ?_⟩
    rw [← hsplit, flat_append] at hnl; exact (List.nodup_append.mp hnl).2.1
  have h0n : (x0 :: flat ls0).Nodup := List.nodup_cons.mpr ⟨fun h => by have := h0.2 _ h; have := H.xM; omega, h0.1⟩
  have hlen : (x0 :: flat ls0).length = (x :: flat (ls.drop k)).length := by
    simp only [List.length_cons, flat_length, hd]
  let f := names (x0 :: flat ls0) (x :: flat (ls.drop k))
  have hfix : ∀ y < M, y ≠ x0 → f y = y := fun y hy hne => names_out fun h => by
    rcases List.mem_cons.mp h with h | h
    · exact hne h
    · have := h0.2 y h; omega
  have hm := names_map h0n hlen
  rw [List.map_cons] at hm
  injection hm with hm1 hm2
  have hm3 : ls0.map (onPair f) = ls.drop k := flat_inj (by rw [flat_map]; exact hm2)
  have e3 : mapLabels f (R ++ row u l h x0 x0 ls0) = R ++ row u l h x x (ls.drop k) := by
    rw [mapLabels_append, row_map, mapLabels_id fun y hy => hfix y (H.below y hy) fun h => H.out.1 (h ▸ hy),
      hfix l H.lM (Ne.symm H.out.2.1), hfix h H.hM (Ne.symm H.out.2.2), hm3]
    show R ++ row u l h (names _ _ x0) (names _ _ x0) _ = _
    rw [hm1]
  have G1 := G.map f (names_inj hnd hlen fun y hy hy' h' => by
    have hy0 : y ≠ x0 := fun h => hy' (by simp [h])
    rcases List.mem_cons.mp h' with h' | h'
    · subst h'
      simp only [labels_append, List.mem_append, mem_row] at hy
      rcases hy with hy | hy | hy | hy | hy | hy
      · exact hx.1 hy
      · exact hx.2.1 hy
      · exact hx.2.2 hy
      · exact hy0 hy
      · exact hy0 hy
      · exact hy' (List.mem_cons_of_mem _ hy)
    · have h1 := hls y (hdM y h')
      have hl := H.lM; have hh := H.hM
      simp only [labels_append, List.mem_append, mem_row] at hy
      rcases hy with hy | hy | hy | hy | hy | hy
      · have := H.below y hy; omega
      · omega
      · omega
      · exact hy0 hy
      · exact hy0 hy
      · exact hy' (List.mem_cons_of_mem _ hy))
  rw [e3] at G1
  obtain ⟨bz, G2, _⟩ := Good.grow_to (X := R) (Y := []) (u := u) (l := l) (h := h) (r := x) (t := x)
    (ls := ls.drop k) (b := b) e2 (k / 2) (ls.take k) bz0 (by simp [k]; omega)
    (by rw [List.append_nil]; exact G1) (by rw [hsplit]; exact hnl) (fun z hz => by
      have h1 := hls z (htM z hz)
      have hl := H.lM; have hh := H.hM
      have h2 : z ≠ x := fun h => hnx (h ▸ htM z hz)
      exact ⟨fun h => by have := H.below z h; omega, by simp [labels], by omega, by omega, h2, h2⟩)
  rw [hsplit, List.append_nil] at G2
  obtain ⟨L', _, h'⟩ := G2.fits
  exact ⟨L', h'⟩

def kinkRot (u : Bool) : Nat := if u then 1 else 0

theorem kink_move {R : Diagram} {u : Bool} {l h x p q : Nat} {A : List Pair} (hpq : p ≠ q)
    (hp : p ∉ labels R ∧ p ≠ l ∧ p ≠ h ∧ p ∉ flat A) :
    applyMove (R ++ row u l h x x (A ++ [(p, q)])) (.r1 (R.length + (A.length + 1)) (kinkRot u)) =
      some (R ++ row u l h q q A) := by
  have e1 : R ++ row u l h x x (A ++ [(p, q)]) = (R ++ row u l h p q A) ++ [col u p x x q] := by
    rw [row_append, List.append_assoc]; rfl
  have e2 : (R ++ row u l h p q A).length = R.length + (A.length + 1) := by rw [List.length_append, row_length]
  have e3 : ((R ++ row u l h p q A) ++ [col u p x x q])[R.length + (A.length + 1)]? = some (col u p x x q) := by
    rw [← e2]; simp
  have e4 : rot (col u p x x q) (kinkRot u) = (x, x, q, p) := by cases u <;> rfl
  have e5 : ((R ++ row u l h p q A) ++ [col u p x x q]).eraseIdx (R.length + (A.length + 1)) = R ++ row u l h p q A := by
    rw [← e2, List.eraseIdx_append_of_length_le (Nat.le_refl _)]; simp
  have e6 : kinkRot u < 4 := by cases u <;> decide
  have e7 : mapLabels (swapIn q p) (R ++ row u l h p q A) = R ++ row u l h q q A := by
    have s : ∀ y, y ≠ p → swapIn q p y = y := fun y hy => by simp [swapIn, hy]
    have sp : swapIn q p p = q := by simp [swapIn]
    rw [mapLabels_append, row_map, mapLabels_id fun y hy => s y fun h => hp.1 (h ▸ hy), s l (Ne.symm hp.2.1),
      s h (Ne.symm hp.2.2.1), sp, s q (Ne.symm hpq)]
    congr 2
    refine flat_inj ?_
    rw [flat_map]
    have := List.map_congr_left (g := id) (l := flat A) fun y hy => s y fun h => hp.2.2.2 (h ▸ hy)
    rwa [List.map_id] at this
  have e8 : (q == p) = false := by simp [Ne.symm hpq]
  rw [e1]
  simp only [applyMove, e3, e4, e5, Option.bind_eq_bind, Option.bind_some, guard, e6, decide_true, beq_self_eq_true,
    Bool.and_self, if_true, Option.pure_def, join, e8, Bool.false_eq_true, if_false, rename_eq, e7]

theorem kink_last {R : Diagram} {u : Bool} {l h x : Nat} (hlh : l ≠ h ∨ R = []) :
    applyMove (R ++ row u l h x x []) (.r1 R.length (kinkRot u)) = some (mapLabels (swapIn h l) R) := by
  have e3 : (R ++ [col u l x x h])[R.length]? = some (col u l x x h) := by simp
  have e4 : rot (col u l x x h) (kinkRot u) = (x, x, h, l) := by cases u <;> rfl
  have e5 : (R ++ [col u l x x h]).eraseIdx R.length = R := by
    rw [List.eraseIdx_append_of_length_le (Nat.le_refl _)]; simp
  have e6 : kinkRot u < 4 := by cases u <;> decide
  simp only [row, applyMove, e3, e4, e5, Option.bind_eq_bind, Option.bind_some, guard, e6, decide_true,
    beq_self_eq_true, Bool.and_self, if_true, Option.pure_def, join, rename_eq, beq_iff_eq]
  split
  · next h => obtain rfl : R = [] := hlh.resolve_left fun h' => h' h.symm
              rfl
  · rfl

/-- Kink by kink, a row with joined right ends goes away. It needs layouts for rows of one and of
two crossings. -/
theorem kinks {R : Diagram} {u : Bool} {l h x0 M : Nat} {p0 : Pair} {L1 L2 L3 : Layout}
    (H1 : Tail R u l h x0 M [] L1) (H2 : Tail R u l h x0 M [p0] L2) (h0 : NewPairs M [p0]) (hlh : l ≠ h ∨ R = [])
    (h3 : L3.fits (mapLabels (swapIn h l) R) = true) :
    ∀ (n : Nat) (ls : List Pair) (x : Nat), ls.length = n → (x :: flat ls).Nodup →
      (x ∉ labels R ∧ x ≠ l ∧ x ≠ h) → (∀ y ∈ flat ls, M ≤ y) →
      Equivalent (R ++ row u l h x x ls) (mapLabels (swapIn h l) R) := by
  have fits : ∀ (ls : List Pair) (x : Nat), (x :: flat ls).Nodup → (x ∉ labels R ∧ x ≠ l ∧ x ≠ h) →
      (∀ y ∈ flat ls, M ≤ y) → ∃ L' : Layout, L'.fits (R ++ row u l h x x ls) = true := by
    intro ls x h1 h2 h3
    rcases Nat.mod_two_eq_zero_or_one ls.length with h | h
    · exact H1.fits ⟨List.nodup_nil, by simp [flat]⟩ ⟨by simp, by simpa using h⟩ h1 h2 h3
    · exact H2.fits h0 ⟨by simp; omega, by simp; omega⟩ h1 h2 h3
  intro n
  induction n with
  | zero =>
    intro ls x hn h1 h2 h4
    have : ls = [] := List.length_eq_zero_iff.mp hn
    subst this
    obtain ⟨L, hL⟩ := fits [] x h1 h2 h4
    exact .move _ L L3 [] hL h3 rfl (kink_last hlh)
  | succ n ih =>
    intro ls x hn h1 h2 h4
    obtain ⟨A, ⟨p, q⟩, rfl⟩ : ∃ A z, ls = A ++ [z] := by
      rcases List.eq_nil_or_concat ls with h | ⟨A, z, h⟩
      · simp [h] at hn
      · exact ⟨A, z, by simpa using h⟩
    have hA : A.length = n := by simpa using hn
    have h5 := (List.nodup_cons.mp h1).2
    rw [flat_append] at h5 h4
    have h5 : (flat A ++ [p, q]).Nodup := h5
    have h4 : ∀ y ∈ flat A ++ [p, q], M ≤ y := h4
    obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp h5
    have hpq : p ≠ q := by simpa using n2
    have hpM := h4 p (by simp); have hqM := h4 q (by simp)
    have hl := H1.lM; have hh := H1.hM
    have o : ∀ y, M ≤ y → y ∉ labels R ∧ y ≠ l ∧ y ≠ h := fun y hy =>
      ⟨fun h => by have := H1.below y h; omega, by omega, by omega⟩
    have hq : (q :: flat A).Nodup := List.nodup_cons.mpr ⟨fun h => n3 q h q (by simp) rfl, n1⟩
    have h4' : ∀ y ∈ flat A, M ≤ y := fun y hy => h4 y (by simp [hy])
    obtain ⟨L, hL⟩ := fits (A ++ [(p, q)]) x h1 h2 (by rw [flat_append]; exact h4)
    obtain ⟨L', hL'⟩ := fits A q hq (o q hqM) h4'
    refine .trans (.move _ L L' [] hL hL' rfl (kink_move hpq ?_)) (ih A q hA hq (o q hqM) h4')
    exact ⟨(o p hpM).1, (o p hpM).2.1, (o p hpM).2.2, fun h => n3 p h p (by simp) rfl⟩

/-! ## The certificate -/

/-- Each step brings the template it leads to and a layout for it with the shortest row. -/
inductive TStep
  | move (m : Move) (T : Temp) (L : Layout) (path : List Nat)
  /-- Go to `T`, from which `m` leads back to the current template. -/
  | undo (m : Move) (T : Temp) (L : Layout) (path : List Nat)
  | change (i : Nat) (T : Temp) (L : Layout)

/-- The steps lead from `T` with `n` changes to spare to a template with `k` to spare. -/
def Temp.check (u : Bool) (M : Nat) (ls0 : List Pair) : Temp → Layout → List TStep → Nat → Temp → Nat → Bool
  | T, _, [], n, F, k => T == F && n == k
  | T, L, .move m T' L' path :: rest, n, F, k =>
    T.moves T' m && T'.ok u M ls0 L' && keepsTogether (T.fill u ls0) L path m && T'.check u M ls0 L' rest n F k
  | T, _, .undo m T' L' path :: rest, n, F, k =>
    T'.moves T m && T'.ok u M ls0 L' && keepsTogether (T'.fill u ls0) L' path m && T'.check u M ls0 L' rest n F k
  | _, _, .change _ _ _ :: _, 0, _, _ => false
  | T, _, .change i T' L' :: rest, n + 1, F, k =>
    i < T.rest.length && T' == { T with rest := change T.rest i } && T'.ok u M ls0 L' &&
      T'.check u M ls0 L' rest n F k

theorem modify_left {α : Type} (f : α → α) (Z : List α) : ∀ (R : List α) (i : Nat), i < R.length →
    (R ++ Z).modify i f = R.modify i f ++ Z
  | [], _, h => by simp at h
  | a :: R, 0, _ => rfl
  | a :: R, i + 1, h => by
    simp only [List.cons_append, List.modify_succ_cons, modify_left f Z R i (by simpa using h)]

theorem Temp.check_sound {u : Bool} {M : Nat} {ls0 ls : List Pair} (h0 : NewPairs M ls0) (hls : NewPairs M ls)
    (hp : Same2 ls0.length ls.length) : ∀ {c : List TStep} {T : Temp} {L : Layout} {n : Nat} {F : Temp} {k : Nat},
    T.ok u M ls0 L = true → T.check u M ls0 L c n F k = true → Unknots (F.fill u ls) k → Unknots (T.fill u ls) n
  | [], T, _, n, F, k, _, h, hf => by
    simp only [Temp.check, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hf
  | .move m T' L' path :: rest, T, L, n, F, k, hT, h, hf => by
    simp only [Temp.check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact .equivalent (Temp.step hT h2 h1 h3 h0 hls hp) (Temp.check_sound h0 hls hp h2 h4 hf)
  | .undo m T' L' path :: rest, T, L, n, F, k, hT, h, hf => by
    simp only [Temp.check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact .equivalent (.symm (Temp.step h2 hT h1 h3 h0 hls hp)) (Temp.check_sound h0 hls hp h2 h4 hf)
  | .change i T' L' :: rest, T, _, 0, _, _, _, h, _ => by simp [Temp.check] at h
  | .change i T' L' :: rest, T, _, n + 1, F, k, _, h, hf => by
    simp only [Temp.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine .change i ?_
    have : change (T.fill u ls) i = T'.fill u ls := by
      rw [h2]
      show (T.rest ++ _).modify i (rot · 1) = T.rest.modify i (rot · 1) ++ _
      exact modify_left _ _ _ _ h1
    rw [this]
    exact Temp.check_sound h0 hls hp h3 h4 hf

/-! ## Finding layouts

Nothing here has to be trusted or proved. `Temp.check` tests every layout and path. -/

def pathFrom (d : Diagram) (es stop : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, path => path
  | n + 1, s, path =>
    let t := look es s
    if t == stop then path else pathFrom d es stop n (round t 1) (edge d (round t 1) :: path)

/-- Round the face beyond a two-sided one. -/
def findPath (d : Diagram) : Move → List Nat
  | .r2 i r _ _ =>
    let s := 4 * i + (r + 3) % 4
    pathFrom d (joins (code d) (List.range (4 * d.length)) 0 0) (4 * i + (r + 2) % 4) (4 * d.length) s [edge d s]
  | _ => []

/-- Steps without the layouts. -/
inductive Short
  | move (m : Move)
  | undo (m : Move) (T : Temp)
  | change (i : Nat)

def Temp.after (T : Temp) (m : Move) : Temp :=
  match openMove T.rest m with
  | some (R, f) => ⟨R, f T.l, f T.h, f T.r, f T.t⟩
  | none => T

def Temp.expand (u : Bool) (ls0 : List Pair) : Temp → List Short → List TStep
  | _, [] => []
  | T, .move m :: rest =>
    let T' := T.after m
    .move m T' (findLayout (T'.fill u ls0)) (findPath (T.fill u ls0) m) :: T'.expand u ls0 rest
  | _, .undo m T' :: rest =>
    .undo m T' (findLayout (T'.fill u ls0)) (findPath (T'.fill u ls0) m) :: T'.expand u ls0 rest
  | T, .change i :: rest =>
    let T' := { T with rest := KnotCert.change T.rest i }
    .change i T' (findLayout (T'.fill u ls0)) :: T'.expand u ls0 rest

/-- The steps work for rows as long as `ls0`, and there is nothing to add for longer ones. -/
def Temp.leads (u : Bool) (M : Nat) (ls0 : List Pair) (T : Temp) (c : List Short) (n : Nat) (F : Temp) (k : Nat) : Bool :=
  let L := findLayout (T.fill u ls0)
  T.ok u M ls0 L && T.check u M ls0 L (T.expand u ls0 c) n F k

theorem Temp.leads_sound {u : Bool} {M : Nat} {ls0 ls : List Pair} {T F : Temp} {c : List Short} {n k : Nat}
    (h : T.leads u M ls0 c n F k = true) (h0 : NewPairs M ls0) (hls : NewPairs M ls)
    (hp : Same2 ls0.length ls.length) (hf : Unknots (F.fill u ls) k) : Unknots (T.fill u ls) n := by
  simp only [Temp.leads, Bool.and_eq_true] at h
  exact Temp.check_sound h0 hls hp h.1 h.2 hf

end KnotCert
