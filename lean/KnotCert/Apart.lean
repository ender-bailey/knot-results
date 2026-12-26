import KnotCert.Carry

/-!
# Pulling two strands apart around the tangle

The last move separates the strand that joins the ends 0 and 1 from the one that joins 2 and 3. It is
allowed only if the diagram does not fall apart, and that depends on the tangle. It follows from both diagrams
being knots: if the region above the tangle and the one below were the same, the numbers of faces would not fit.
-/

namespace KnotCert

theorem IsTangle.det {X : Diagram} (h : IsTangle X) (k : Nat) {next : List Nat} (hn : ∀ e < 4, next.getD e 0 < 4) :
    Det (Hops k next X) := by
  intro s t t' ⟨h1, h2, h3, h4⟩ ⟨_, h2', h3', h4'⟩
  have he : edge X t = edge X t' := h4.trans h4'.symm
  split at h4
  · next hr => exact h.one h2 h2' (by rw [h4]; exact hn _ hr) he
  · next hr =>
    have := h.inner _ (edge_mem (d := X) (s := t) (by omega)) (by omega)
    rw [← count_places] at this
    obtain ⟨a, b, hab⟩ := two_of_length this
    have key : ∀ u < 4 * X.length, edge X u = edge X t → u = a ∨ u = b := fun u hu hut => by
      have : u ∈ (List.range (4 * X.length)).filter (edge X · == edge X t) := by simp [hu, hut]
      rw [hab] at this; simpa using this
    have k1 := key _ (round_lt h1) h4.symm
    have k2 := key t h2 rfl
    have k3 := key t' h2' he.symm
    omega

theorem Walk.cut {S : Nat → Nat → Prop} {t : Nat} : ∀ {xs : List Nat} {s : Nat}, Walk S s xs t →
    ∃ ys, Walk S s ys t ∧ ∀ y ∈ ys, y ∈ xs ∧ y ≠ t
  | [], s, h => ⟨[], h, by simp⟩
  | x :: xs, s, h => by
    by_cases hx : x = t
    · subst hx; exact ⟨[], h.1, by simp⟩
    · obtain ⟨ys, h1, h2⟩ := h.2.cut
      refine ⟨x :: ys, ⟨h.1, h1⟩, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨by simp, hx⟩
      · exact ⟨List.mem_cons_of_mem _ (h2 y hy).1, (h2 y hy).2⟩

/-- The two regions beyond the ends of the two-sided face are different: no face of the tangle's
diagram leaves through 1 and through 2. -/
theorem apart_faces {X : Diagram} {c o₁ o₂ c' o₁' o₂' : Bool} {zb zb' : Bits} (h : Fitting around X c o₁ o₂ zb)
    (h' : Fitting shut X c' o₁' o₂' zb') : ∃ g a, Cyc (Hops 1 around.face X) g ∧ a ∈ g ∧ a < 4 * X.length ∧
      edge X (round a 1) = 2 ∧ ∀ b ∈ g, b < 4 * X.length ∧ edge X (round b 1) ≠ 1 := by
  obtain ⟨G, g1, g2, g3⟩ := h.faces
  obtain ⟨G', g1', g2', g3'⟩ := h'.faces
  obtain ⟨a₀, ha₀, he₀⟩ := h.tangle.place (e := 2) (by omega)
  have ha : round a₀ 3 < 4 * X.length := round_lt ha₀
  have hea : edge X (round (round a₀ 3) 1) = 2 := by rw [round_round, round_four, he₀]
  generalize round a₀ 3 = a at ha hea
  obtain ⟨g, hg, hag⟩ := List.mem_flatten.mp (g2.mem_iff.mpr (List.mem_range.mpr ha))
  have hlt : ∀ b ∈ g, b < 4 * X.length := fun b hb =>
    List.mem_range.mp (g2.mem_iff.mp (List.mem_flatten.mpr ⟨g, hg, hb⟩))
  refine ⟨g, a, g3 g hg, hag, ha, hea, fun b hb => ⟨hlt b hb, fun heb => ?_⟩⟩
  -- otherwise this face splits in two when the ends are joined, which gives one face too many
  have hab : a ≠ b := fun h => by rw [h, heb] at hea; contradiction
  have det' : Det (Hops 1 shut.face X) := h.tangle.det 1 fun e he => (shut_fine.1 e he).1
  have pG : G.flatten.Perm (g ++ (G.erase g).flatten) := by simpa using (List.perm_cons_erase hg).flatten
  have nG := g2.nodup_iff.mpr List.nodup_range
  have nn := pG.nodup_iff.mp nG
  have ng : g.Nodup := (List.nodup_append.mp nn).1
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem hag
  have w := (g3 _ hg).turn
  have pt : (as ++ a :: bs).Perm (a :: (bs ++ as)) := by
    refine List.perm_middle.trans (List.Perm.cons _ List.perm_append_comm)
  have hb' : b ∈ bs ++ as := by
    rcases List.mem_cons.mp (pt.mem_iff.mp hb) with h | h
    · exact absurd h.symm hab
    · exact h
  obtain ⟨u, v, huv⟩ := List.append_of_mem hb'
  rw [huv] at w pt
  obtain ⟨w1, w2⟩ := walk_append.mp w
  -- the same steps, except after `a` and `b`
  have same : ∀ x y, edge X (round x 1) ≠ 1 → edge X (round x 1) ≠ 2 → Hops 1 around.face X x y → Hops 1 shut.face X x y := by
    rintro x y n1 n2 ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, h4.trans ?_⟩
    split
    · next h5 =>
      have : edge X (round x 1) = 0 ∨ edge X (round x 1) = 3 := by omega
      rcases this with h | h <;> rw [h] <;> rfl
    · rfl
  have swap1 : ∀ y, Hops 1 around.face X b y → Hops 1 shut.face X a y := by
    rintro y ⟨h1, h2, h3, h4⟩
    rw [if_pos (by omega), heb] at h4
    have h4 : edge X y = 3 := h4
    refine ⟨ha, h2, fun h => ?_, by rw [if_pos (by omega), hea, h4]; rfl⟩
    rw [h, h4] at hea; contradiction
  have swap2 : ∀ y, Hops 1 around.face X a y → Hops 1 shut.face X b y := by
    rintro y ⟨h1, h2, h3, h4⟩
    rw [if_pos (by omega), hea] at h4
    have h4 : edge X y = 0 := h4
    refine ⟨hlt b hb, h2, fun h => ?_, by rw [if_pos (by omega), heb, h4]; rfl⟩
    rw [h, h4] at heb; contradiction
  have nt := pt.nodup_iff.mp ng
  have other : ∀ x ∈ as ++ a :: bs, x ≠ a → x ≠ b → edge X (round x 1) ≠ 1 ∧ edge X (round x 1) ≠ 2 := by
    intro x hx n1 n2
    have hx' := hlt x hx
    refine ⟨fun h1 => n2 ?_, fun h1 => n1 ?_⟩
    · exact round_inj (k := 1) (h.tangle.one (round_lt hx') (round_lt (hlt b hb)) (by omega) (by rw [h1, heb]))
    · exact round_inj (k := 1) (h.tangle.one (round_lt hx') (round_lt ha) (by omega) (by rw [h1, hea]))
  have go : ∀ {xs : List Nat} {s s' t : Nat}, (∀ x ∈ xs, x ∈ as ++ a :: bs ∧ x ≠ a ∧ x ≠ b) →
      (∀ y, Hops 1 around.face X s y → Hops 1 shut.face X s' y) → Walk (Hops 1 around.face X) s xs t →
      Walk (Hops 1 shut.face X) s' xs t := by
    intro xs
    induction xs with
    | nil => intro s s' t _ hs hw; exact hs _ hw
    | cons x xs ih =>
      intro s s' t hx hs hw
      obtain ⟨m1, m2, m3⟩ := hx x (by simp)
      obtain ⟨n1, n2⟩ := other x m1 m2 m3
      exact ⟨hs _ hw.1, ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (fun y => same x y n1 n2) hw.2⟩
  have nuv := List.nodup_cons.mp nt
  have nv := List.nodup_append.mp nuv.2
  have nb := List.nodup_cons.mp nv.2.1
  have c1 : Cyc (Hops 1 shut.face X) (a :: v) := go (fun x hx => ⟨pt.mem_iff.mpr (by simp [hx]),
    fun h => nuv.1 (by rw [← h]; simp [hx]), fun h => nb.1 (h ▸ hx)⟩) swap1 w2
  have c2 : Cyc (Hops 1 shut.face X) (b :: u) := go (fun x hx => ⟨pt.mem_iff.mpr (by simp [hx]),
    fun h => nuv.1 (by rw [← h]; simp [hx]), fun h => nv.2.2 x hx b (by simp) h⟩) swap2 w1
  have rest : ∀ f ∈ G.erase (as ++ a :: bs), Cyc (Hops 1 shut.face X) f := by
    intro f hf
    refine (g3 f (List.mem_of_mem_erase hf)).mono fun x hx y _ hxy => ?_
    have hxG : x ∈ (G.erase (as ++ a :: bs)).flatten := List.mem_flatten.mpr ⟨f, hf, hx⟩
    have hx' : x < 4 * X.length := List.mem_range.mp (g2.mem_iff.mp (pG.mem_iff.mpr (List.mem_append_right _ hxG)))
    have ne : ∀ z ∈ as ++ a :: bs, x ≠ z := fun z hz h => (List.nodup_append.mp nn).2.2 z hz x hxG h.symm
    refine same x y (fun h1 => ne b hb ?_) (fun h1 => ne a hag ?_) hxy
    · exact round_inj (k := 1) (h.tangle.one (round_lt hx') (round_lt (hlt b hb)) (by omega) (by rw [h1, heb]))
    · exact round_inj (k := 1) (h.tangle.one (round_lt hx') (round_lt ha) (by omega) (by rw [h1, hea]))
  have p2 : ((a :: v) :: (b :: u) :: G.erase (as ++ a :: bs)).flatten.Perm G'.flatten := by
    refine List.Perm.trans ?_ (g2.trans g2'.symm)
    refine List.Perm.trans ?_ pG.symm
    simp only [List.flatten_cons]
    rw [← List.append_assoc]
    refine List.Perm.append_right _ (List.Perm.trans ?_ pt.symm)
    simp only [List.cons_append]
    refine List.Perm.cons _ ?_
    exact List.perm_append_comm.trans List.perm_middle.symm |>.trans (by simp)
  have := cycles_count det' (F := (a :: v) :: (b :: u) :: G.erase (as ++ a :: bs)) (G := G') (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | hf
    · exact c1
    · exact c2
    · exact rest f hf) g3' (p2.nodup_iff.mpr (g2'.nodup_iff.mpr List.nodup_range)) p2
  have l1 := (List.perm_cons_erase hg).length_eq
  simp only [List.length_cons] at this l1
  have k1 : around.faces = 3 := rfl
  have k2 : shut.faces = 2 := rfl
  omega

/-! ## The path that `keepsTogether` asks for -/

theorem paint_get : ∀ {d : Diagram} {bits : Bits} {q : Nat}, bits.length = d.length → (hq : q < d.length) →
    (paint d bits)[q]? = some (match d.getD q (0, 0, 0, 0), bits.getD q (false, false, false) with
      | (a, b, c, e), (w, o, p) => ⟨a, b, c, e, true, w, o, p⟩)
  | [], _, _, _, hq => by simp at hq
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: d, _ :: bits, q + 1, h, hq => paint_get (d := d) (bits := bits) (by simpa using h) (by simpa using hq)

theorem corner_mem {d : Diagram} {bits : Bits} {i j : Nat} {w : Bool} (hl : bits.length = d.length) {s : Nat}
    (hs : s < 4 * d.length) (hi : s / 4 ≠ i) (hj : s / 4 ≠ j) (hij : i ≠ j) (hw : (endAt bits s).1 = w) :
    (edge d s, edge d (round s 1)) ∈ corners w (((paint d bits).eraseIdx (max i j)).eraseIdx (min i j)) := by
  have hP : (paint d bits).length = d.length := paint_len hl
  have hq : s / 4 < d.length := by omega
  have hC := paint_get hl hq
  generalize hCe : (match d.getD (s / 4) (0, 0, 0, 0), bits.getD (s / 4) (false, false, false) with
        | (a, b, c, e), (w, o, p) => (⟨a, b, c, e, true, w, o, p⟩ : Coloured)) = C at hC
  have hm : C ∈ ((paint d bits).eraseIdx (max i j)).eraseIdx (min i j) := by
    refine List.mem_eraseIdx_iff_getElem?.mpr ?_
    by_cases hlt : s / 4 < max i j
    · exact ⟨s / 4, by omega, by rw [List.getElem?_eraseIdx_of_lt hlt]; exact hC⟩
    · exact ⟨s / 4 - 1, by omega, by
        rw [List.getElem?_eraseIdx_of_ge (by omega), show s / 4 - 1 + 1 = s / 4 by omega]; exact hC⟩
  refine List.mem_flatMap.mpr ⟨C, hm, ?_⟩
  have e1 : (round s 1) % 4 = (s % 4 + 1) % 4 := by simp only [round]; omega
  simp only [edge, round_div, e1]
  simp only [endAt] at hw
  subst hCe
  rcases hd : d.getD (s / 4) (0, 0, 0, 0) with ⟨a, b, c, e⟩
  rcases hb : bits.getD (s / 4) (false, false, false) with ⟨w', o, p⟩
  rw [hb] at hw
  rcases mod_four s with h | h | h | h <;> rw [h] at hw ⊢ <;> cases w' <;> cases w <;> simp_all [endBits]

theorem walk_linked {d : Diagram} {bits : Bits} {i j : Nat} {w : Bool} (hl : bits.length = d.length) (hij : i ≠ j) {t : Nat} :
    ∀ {xs : List Nat} {s : Nat}, Walk (Leads 1 d) s xs t →
      (∀ x ∈ xs, x / 4 ≠ i ∧ x / 4 ≠ j ∧ (endAt bits x).1 = w) →
      Linked (corners w (((paint d bits).eraseIdx (max i j)).eraseIdx (min i j))) (edge d (round s 1)) (edge d t)
  | [], s, h, _ => by rw [h.2.2.1]; exact .refl _
  | x :: xs, s, h, hx => by
    obtain ⟨h1, h2, h3⟩ := hx x (by simp)
    rw [h.1.2.2.1]
    exact .step (.inl (corner_mem hl h.1.2.1 h1 h2 hij h3)) (walk_linked hl hij h.2 fun y hy => hx y (List.mem_cons_of_mem _ hy))

/-- The region beyond the first crossing goes round from the end 2, and meets the two crossings only once there. -/
def Temp.apart (T : Temp) (W : Ways) (i r j : Nat) : Bool :=
  i < T.rest.length && j < T.rest.length && i != j && (W.sides.getD 2 []).contains (4 * i + (r + 2) % 4) &&
    (W.sides.getD 2 []).all fun p => p == 4 * i + (r + 2) % 4 || (p / 4 != i && p / 4 != j)

theorem apart_step {T T' : Temp} {M : Nat} {W W' : Ways} {X : Diagram} {i r j s : Nat} (h : W.seals around T M = true)
    (h' : W'.seals shut T' M = true) (hm : T.moves T' (.r2 i r j s) = true) (ha : T.apart W i r j = true)
    {c o₁ o₂ c' o₁' o₂' : Bool} {zb zb' : Bits} (hX : Fitting around X c o₁ o₂ zb) (hX' : Fitting shut X c' o₁' o₂' zb') :
    Equivalent (T.plug M X) (T'.plug M X) := by
  obtain ⟨L, l1, l2⟩ := hX.fits around_fine h
  obtain ⟨L', _, l3⟩ := hX'.fits shut_fine h'
  have G := glue around_fine h hX
  have hmove := Temp.moves_plug hm (seals_below h) X
  have hlen := G.len
  obtain ⟨b, vw, vf⟩ := L
  simp only at l1; subst l1
  have hA : (W.tints T.rest.length c o₁ o₂).length = T.rest.length := tints_length ..
  generalize W.tints T.rest.length c o₁ o₂ = A at *
  simp only [Ways.seals, Bool.and_eq_true] at h
  obtain ⟨w1, w2, w3, _⟩ := Ways.ok_spec h.1
  simp only [Temp.apart, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.contains_eq_mem, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at ha
  obtain ⟨⟨⟨⟨hi, hj⟩, hij⟩, hc1⟩, honly⟩ := ha
  have hct : c = true := by have := hX.tone_in; simpa [around] using this
  subst hct
  obtain ⟨g, a, g1, hag, ha4, hea, hg⟩ := apart_faces hX hX'
  have hcyc : Cyc (Leads 1 (T.plug M X)) (filled (4 * T.rest.length + ·) (out 1 W.sides X) g) :=
    Cyc.fill (fun a b h => hop_walk (fun e he => (around_fine.face e he).1) w3 h) g1
  let c₁ := 4 * i + (r + 2) % 4
  have hin : c₁ ∈ filled (4 * T.rest.length + ·) (out 1 W.sides X) g :=
    List.mem_flatMap.mpr ⟨a, hag, List.mem_cons_of_mem _ (by rw [out, if_pos (by omega), hea]; exact hc1)⟩
  -- one colour all the way round
  have right : ∀ x, endAt (A ++ zb) (4 * T.rest.length + x) = endAt zb x := fun x => by rw [← hA]; exact endAt_right _ _ _
  have exit : ∀ x < 4 * X.length, edge X (round x 1) < 4 → (endAt zb x).1 = !(tone true o₁ o₂ (edge X (round x 1))).1 := by
    intro x hx he
    rw [← hX.ends _ (round_lt hx) he, endAt_one]; simp
  have colour := hcyc.keep (P := fun x => (endAt (A ++ zb) x).1 = true) (fun x y hxy hx => by rw [G.step_colour hxy, hx])
    (x := 4 * T.rest.length + a) (List.mem_flatMap.mpr ⟨a, hag, List.mem_cons_self ..⟩) (by
      rw [right, exit a ha4 (by omega), hea]; rfl)
  have clear : ∀ y ∈ filled (4 * T.rest.length + ·) (out 1 W.sides X) g, y ≠ c₁ → y / 4 ≠ i ∧ y / 4 ≠ j := by
    intro y hy hne
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨hx4, hx1⟩ := hg x hx
    rcases List.mem_cons.mp hy with rfl | hy
    · show (4 * T.rest.length + x) / 4 ≠ i ∧ (4 * T.rest.length + x) / 4 ≠ j; omega
    · simp only [out] at hy
      split at hy
      · next he =>
        have hcol := colour (4 * T.rest.length + x) (List.mem_flatMap.mpr ⟨x, hx, List.mem_cons_self ..⟩)
        rw [right, exit x hx4 he] at hcol
        have : edge X (round x 1) = 0 ∨ edge X (round x 1) = 2 ∨ edge X (round x 1) = 3 := by omega
        rcases this with h | h | h <;> rw [h] at hcol hy
        · simp [tone] at hcol
        · rcases honly y hy with h | h
          · exact absurd h hne
          · exact h
        · simp [tone] at hcol
      · simp at hy
  obtain ⟨as, bs, hab⟩ := List.append_of_mem hin
  have hw := (hab ▸ hcyc).turn
  obtain ⟨ys, y1, y2⟩ := hw.cut
  have hmem : ∀ y ∈ ys, y ∈ filled (4 * T.rest.length + ·) (out 1 W.sides X) g := fun y hy => by
    have := (y2 y hy).1
    rw [hab]; simp only [List.mem_append, List.mem_cons] at this ⊢
    rcases this with h | h <;> simp [h]
  have link := walk_linked (bits := A ++ zb) (i := i) (j := j) (w := true) hlen hij y1 fun y hy =>
    ⟨(clear y (hmem y hy) (y2 y hy).2).1, (clear y (hmem y hy) (y2 y hy).2).2, colour y (hmem y hy)⟩
  obtain ⟨path, p1, p2, p3⟩ := link.symm.path
  refine .move _ ⟨A ++ zb, vw, vf⟩ L' path l2 l3 ?_ hmove
  have hr1 : round c₁ 1 = 4 * i + (r + 3) % 4 := by simp only [round, c₁]; omega
  rw [hr1] at p2
  have hi' : i < (T.plug M X).length := by rw [plug_length]; omega
  have hPl : (paint (T.plug M X) (A ++ zb)).length = (T.plug M X).length := paint_len hlen
  simp only [keepsTogether]
  rw [List.getElem?_eq_getElem (by omega)]
  simp only [Bool.and_eq_true, beq_iff_eq]
  have hwhite : ((paint (T.plug M X) (A ++ zb))[i]'(by omega)).white = (r % 2 == 0) := by
    have hc := colour c₁ hin
    have hg := paint_get hlen hi'
    rw [List.getElem?_eq_getElem (by omega)] at hg
    rw [Option.some.inj hg]
    simp only [endAt, show c₁ / 4 = i by omega, show c₁ % 4 = (r + 2) % 4 by omega] at hc
    rcases (T.plug M X).getD i (0, 0, 0, 0) with ⟨a, b, c, e⟩
    rcases hb : (A ++ zb).getD i (false, false, false) with ⟨w', o, p⟩
    rw [hb] at hc
    have h4 := mod_four r
    rcases h4 with h | h | h | h
    · rw [show (r + 2) % 4 = 2 by omega] at hc; rw [show r % 2 = 0 by omega]; simpa [endBits] using hc
    · rw [show (r + 2) % 4 = 3 by omega] at hc; rw [show r % 2 = 1 by omega]; simpa [endBits] using hc
    · rw [show (r + 2) % 4 = 0 by omega] at hc; rw [show r % 2 = 0 by omega]; simpa [endBits] using hc
    · rw [show (r + 2) % 4 = 1 by omega] at hc; rw [show r % 2 = 1 by omega]; simpa [endBits] using hc
  exact ⟨⟨p1, p2⟩, by rw [hwhite]; simpa using p3⟩

end KnotCert
