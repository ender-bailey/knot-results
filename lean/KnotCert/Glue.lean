import KnotCert.Split

/-!
# Any tangle that fits one template fits every other

`glue`: if `X` fits a kind of outside, then every template of that kind with `X` in the gap is a planar
knot diagram.
-/

namespace KnotCert

/-- One closed walk along the knot, with colours and directions that agree, and the right number of faces. -/
theorem good_of_walk {d : Diagram} {bits : Bits} {V : List Nat} {F : List (List Nat)} (h1 : bits.length = d.length)
    (h2 : Cyc (fun s t => Leads 2 d s t ∧ endAt bits t = opp (endAt bits (round s 2))) V)
    (h3 : (V ++ V.map (round · 2)).Perm (List.range (4 * d.length))) (h4 : (V.map (edge d)).Nodup)
    (h5 : F.length = d.length + 2) (h6 : F.flatten.Perm (List.range (4 * d.length))) (h7 : ∀ f ∈ F, Cyc (Leads 1 d) f) :
    Good d bits := by
  let f : Nat → End := fun s => (edge d s, endAt bits s)
  have hV : ∀ s ∈ V, s < 4 * d.length := fun s hs => List.mem_range.mp (h3.mem_iff.mp (List.mem_append_left _ hs))
  have key : ∀ {W : List Nat} {s t : Nat}, Walk (fun s t => Leads 2 d s t ∧ endAt bits t = opp (endAt bits (round s 2))) s W t →
      follows d (s :: W) = true ∧ (s :: W).map (fun y => f (round y 2)) = (W ++ [t]).map fun y => opposite (f y) := by
    intro W
    have one : ∀ {s t}, Leads 2 d s t ∧ endAt bits t = opp (endAt bits (round s 2)) → f (round s 2) = opposite (f t) := by
      rintro s t ⟨⟨_, _, h, _⟩, h'⟩
      simp only [f, opposite, h, h', opp, Bool.not_not]
    induction W with
    | nil =>
      intro s t h
      refine ⟨by simp only [follows, decide_eq_true_eq]; have := h.1.1; omega, by simp [one h]⟩
    | cons a W ih =>
      intro s t h
      obtain ⟨i1, i2⟩ := ih h.2
      refine ⟨?_, by rw [List.map_cons, i2, one h.1]; rfl⟩
      simp only [follows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨by have := h.1.1.1; omega, h.1.1.2.2.1⟩, i1⟩
  cases V with
  | nil => exact h2.elim
  | cons x W =>
  obtain ⟨k1, k2⟩ := key h2
  refine ⟨h1, ⟨(x :: W).map f, x :: W, ?_, ?_, ?_, k1, fun i hi => ?_⟩, ⟨F, h5, h6, fun g hg => ?_⟩⟩
  · rw [ends_range h1]
    refine (h3.symm.map f).trans (.trans ?_ (both_split _).symm)
    rw [List.map_append, List.map_map]
    refine List.Perm.append_left _ ?_
    show ((x :: W).map fun y => f (round y 2)).Perm _
    rw [k2, List.map_map]
    exact (List.perm_append_comm (l₁ := W) (l₂ := [x])).map _
  · rw [List.map_map]; exact h4
  · intro y hy
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map_of_mem hs
  · have at' : ∀ k < 4, 4 * i + k ∈ x :: W ∨ 4 * i + (k + 2) % 4 ∈ x :: W := by
      intro k hk
      have := h3.mem_iff.mpr (List.mem_range.mpr (show 4 * i + k < 4 * d.length by omega))
      rcases List.mem_append.mp this with h | h
      · exact .inl h
      · obtain ⟨s, hs, hsk⟩ := List.mem_map.mp h
        right
        have : s = 4 * i + (k + 2) % 4 := by simp only [round] at hsk; omega
        rwa [← this]
    exact ⟨at' 0 (by omega), at' 1 (by omega)⟩
  · refine (goes_cyc fun s hs => ?_).mpr (h7 g hg)
    exact List.mem_range.mp (h6.mem_iff.mp (List.mem_flatten.mpr ⟨g, hg, hs⟩))

/-! ## The check for both directions of each strand and both colourings -/

/-- The ends through which the knot leaves the tangle. -/
def leaving (o₁ o₂ : Bool) : List Nat := [if o₁ then 1 else 0, if o₂ then 3 else 2]

/-- Colours and directions agree along a way through the template. -/
def shades (bits : Bits) : Bool × Bool → List Nat → Bool × Bool → Bool
  | f, [], f' => f' == opp f
  | f, p :: D, f' => endAt bits p == opp f && shades bits (endAt bits (round p 2)) D f'

/-- The places where the knot enters a crossing, and its colour there. -/
def shadesOf : Bool → List Nat → List (Nat × Bool)
  | _, [] => []
  | c, p :: D => (p, !c) :: shadesOf (!c) D

/-- For each crossing, whether its first corner is white, and whether the knot enters at the first and at the
second place. Each is one binary digit. -/
def digits : List (Nat × Bool) → Nat → Nat → Nat → Nat × Nat × Nat
  | [], w, o, p => (w, o, p)
  | (s, c) :: S, w, o, p =>
    let b := 1 <<< (s / 4)
    match s % 4 with
    | 0 => digits S (if c then w ||| b else w) (o ||| b) p
    | 1 => digits S w o (p ||| b)
    | 2 => digits S (if c then w ||| b else w) o p
    | _ => digits S w o p

/-- Colours and directions for the template. Nothing here has to be trusted. -/
def Ways.tints (W : Ways) (n : Nat) (c o₁ o₂ : Bool) : Bits :=
  match digits ((leaving o₁ o₂).flatMap fun e => shadesOf (tone c o₁ o₂ e).1 (W.strands.getD e [])) 0 0 0 with
  | (w, o, p) => (List.range n).map fun i => ((w >>> i) % 2 == 1, (o >>> i) % 2 == 1, (p >>> i) % 2 == 1)

def Ways.seals (K : Kind) (T : Temp) (M : Nat) (W : Ways) : Bool :=
  W.ok K T M && K.tones.all fun c => [true, false].all fun o₁ => [true, false].all fun o₂ =>
    let bits := W.tints T.rest.length c o₁ o₂
    let D := (leaving o₁ o₂).flatMap (W.strands.getD · [])
    bits.length == T.rest.length &&
    (leaving o₁ o₂).all (fun e => shades bits (tone c o₁ o₂ e) (W.strands.getD e []) (tone c o₁ o₂ (across.getD e 0))) &&
    tick (D ++ D.map (round · 2)) 0 == some (2 ^ (4 * T.rest.length) - 1) &&
    (tick ((leaving o₁ o₂).map (fun e => T.end' (across.getD e 0)) ++ D.map (edge T.rest)) 0).isSome

theorem Walk.both {S S' : Nat → Nat → Prop} : ∀ {xs : List Nat} {s t : Nat}, Walk S s xs t → Walk S' s xs t →
    Walk (fun a b => S a b ∧ S' a b) s xs t
  | [], _, _, h, h' => ⟨h, h'⟩
  | _ :: _, _, _, h, h' => ⟨⟨h.1, h'.1⟩, h.2.both h'.2⟩

theorem shades_walk {A B : Bits} {b : Nat} {f' : Bool × Bool} (hb : endAt B b = f') : ∀ {D : List Nat} {s : Nat} {f : Bool × Bool},
    shades A f D f' = true → (∀ p ∈ D, p < 4 * A.length) → endAt (A ++ B) (round s 2) = f →
    Walk (fun s t => endAt (A ++ B) t = opp (endAt (A ++ B) (round s 2))) s D (4 * A.length + b)
  | [], s, f, h, _, hs => by
    simp only [shades, beq_iff_eq] at h
    show endAt (A ++ B) _ = _
    rw [endAt_right, hb, hs, h]
  | p :: D, s, f, h, hD, hs => by
    simp only [shades, Bool.and_eq_true, beq_iff_eq] at h
    have hp := hD p (by simp)
    refine ⟨show endAt (A ++ B) p = opp _ by rw [endAt_left hp, hs, h.1], shades_walk hb h.2 (fun q hq => hD q (List.mem_cons_of_mem _ hq)) ?_⟩
    rw [endAt_left (round_lt hp)]

theorem leaving_spec : ∀ c o₁ o₂ : Bool, ∀ e < 4,
    (e ∈ leaving o₁ o₂ ↔ (tone c o₁ o₂ e).2 = false) ∧ (e ∈ (leaving o₁ o₂).map (across.getD · 0) ↔ (tone c o₁ o₂ e).2 = true) := by
  decide

theorem leaving_nodup : ∀ o₁ o₂ : Bool, (leaving o₁ o₂).Nodup ∧ ((leaving o₁ o₂).map (across.getD · 0)).Nodup ∧
    ∀ e ∈ leaving o₁ o₂, e < 4 := by decide

theorem glue_walk {K : Kind} (hK : K.Fine) {T : Temp} {M : Nat} {W : Ways} {X : Diagram} (hW : W.seals K T M = true)
    {c o₁ o₂ : Bool} {zb : Bits} (hX : Fitting K X c o₁ o₂ zb) :
    Good (T.plug M X) (W.tints T.rest.length c o₁ o₂ ++ zb) ∧
      ∃ V, Cyc (Leads 2 (T.plug M X)) V ∧ (V ++ V.map (round · 2)).Perm (List.range (4 * (T.plug M X).length)) := by
  simp only [Ways.seals, Bool.and_eq_true, List.all_eq_true] at hW
  obtain ⟨hok, hall⟩ := hW
  have := hall c hX.tone_in o₁ (by cases o₁ <;> simp) o₂ (by cases o₂ <;> simp)
  clear hall
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := this
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := Ways.ok_spec hok
  obtain ⟨tR, tl, th, tr, tt⟩ := Temp.below_iff.mp w1
  generalize W.tints T.rest.length c o₁ o₂ = A at *
  obtain ⟨g, g1, g2, g3⟩ := hX.walk
  obtain ⟨J, j1, j2, j3⟩ := hX.faces
  let n := T.rest.length
  let m := X.length
  let ι : Nat → Nat := (4 * n + ·)
  let D := (leaving o₁ o₂).flatMap (W.strands.getD · [])
  have hg : ∀ a ∈ g, a < 4 * m := fun a ha => List.mem_range.mp (g2.mem_iff.mp (List.mem_append_left _ ha))
  have pS := tick_range s3
  have pF := tick_range w4
  have hD : ∀ x ∈ D, x < 4 * n := fun x hx => List.mem_range.mp (pS.mem_iff.mp (List.mem_append_left _ hx))
  have ends4 : ∀ e, T.end' e < M := fun e => by
    match e with
    | 0 => exact tl
    | 1 => exact th
    | 2 => exact tr
    | _ + 3 => exact tt
  -- where the knot leaves the tangle
  have exits : ((g.map fun a => edge X (round a 2)).filter (· < 4)).Perm (leaving o₁ o₂) := by
    have inj : ∀ a ∈ g, ∀ b ∈ g, edge X (round a 2) < 4 → edge X (round a 2) = edge X (round b 2) → a = b :=
      fun a ha b hb h h' => round_inj (hX.tangle.one (round_lt (hg a ha)) (round_lt (hg b hb)) h h')
    have ng : g.Nodup := (List.nodup_append.mp (g2.nodup_iff.mpr List.nodup_range)).1
    refine (List.perm_ext_iff_of_nodup ?_ (leaving_nodup _ _).1).mpr fun e => ?_
    · rw [List.filter_map]
      refine List.pairwise_map.mpr ((ng.filter _).imp_of_mem ?_)
      intro a b ha hb hne he
      obtain ⟨ha, h4⟩ := List.mem_filter.mp ha
      obtain ⟨hb, _⟩ := List.mem_filter.mp hb
      exact hne (inj a ha b hb (by simpa using h4) he)
    · simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, h4⟩
        rw [(leaving_spec c o₁ o₂ _ h4).1, ← hX.ends _ (round_lt (hg a ha)) h4, endAt_two, g3 a ha]; rfl
      · intro he
        have h4 := (leaving_nodup _ _).2.2 e he
        obtain ⟨s, hs, hse⟩ := hX.tangle.place h4
        refine ⟨⟨round s 2, ?_, by rw [round_round, round_four, hse]⟩, h4⟩
        have hf := hX.ends s hs (by omega)
        rw [hse] at hf
        have hf2 := ((leaving_spec c o₁ o₂ e h4).1.mp he)
        rw [← hf] at hf2
        rcases List.mem_append.mp (g2.mem_iff.mpr (List.mem_range.mpr hs)) with h | h
        · rw [g3 s h] at hf2; contradiction
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
          rwa [round_round, round_four]
  have pO : (g.flatMap (out 2 W.strands X)).Perm D := by
    rw [out_flat]; exact exits.flatMap_right _
  have pV := (filled_perm ι (out 2 W.strands X) g).trans (pO.append_left _)
  -- the walk along the whole knot
  have hV : Cyc (fun s t => Leads 2 (T.plug M X) s t ∧ endAt (A ++ zb) t = opp (endAt (A ++ zb) (round s 2)))
      (filled ι (out 2 W.strands X) g) := by
    refine Cyc.fill (Sz := fun a b => Hops 2 across X a b ∧ a ∈ g ∧ b ∈ g) ?_ (g1.mono fun a ha b hb h => ⟨h, ha, hb⟩)
    rintro a b ⟨h, ha, hb⟩
    refine (hop_walk (fun e he => (across_fine e he).1) w2 h).both ?_
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hAn : 4 * A.length = 4 * T.rest.length := by rw [s1]
    show Walk _ (4 * T.rest.length + a) _ (4 * T.rest.length + b)
    rw [← hAn]
    have hr : endAt (A ++ zb) (round (4 * A.length + a) 2) = endAt zb (round a 2) := by rw [round_add, endAt_right]
    simp only [out]
    split
    · next he =>
      rw [if_pos he] at h4
      have hl : edge X (round a 2) ∈ leaving o₁ o₂ := by
        rw [(leaving_spec c o₁ o₂ _ he).1, ← hX.ends _ (round_lt h1) he, endAt_two, g3 a ha]; rfl
      refine shades_walk ?_ (s2 _ hl) (fun p hp => ?_) (by rw [hr, hX.ends _ (round_lt h1) he])
      · rw [hX.ends b h2 (by rw [h4]; exact (across_fine _ he).1), h4]
      · rw [hAn]; exact passes_lt (w2 _ he) p hp
    · next he =>
      rw [if_neg he] at h4
      show endAt (A ++ zb) _ = _
      rw [endAt_right, hr, hX.mates _ (round_lt h1) _ h2 h3 h4.symm]
  have hperm : (filled ι (out 2 W.strands X) g ++ (filled ι (out 2 W.strands X) g).map (round · 2)).Perm
      (List.range (4 * (T.plug M X).length)) := by
    rw [plug_length]
    refine (pV.append (pV.map (round · 2))).trans ?_
    have : (g.map ι).map (round · 2) = (g.map (round · 2)).map ι := by
      simp only [List.map_map]; exact List.map_congr_left fun a _ => round_add _ _ _
    rw [List.map_append, this, range_two]
    refine List.Perm.trans ?_ List.perm_append_comm
    refine List.Perm.trans ?_ ((g2.map ι).append pS)
    rw [List.map_append]
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  refine ⟨good_of_walk (F := J.map (filled ι (out 1 W.sides X)) ++ W.closed)
    (by rw [List.length_append, s1, hX.len, plug_length]) hV hperm ?_ ?_ ?_ ?_, _, hV.mono fun _ _ _ _ h => h.1, hperm⟩
  · -- no edge is met twice
    refine (pV.map _).nodup_iff.mpr ?_
    obtain ⟨e, s4⟩ := Option.isSome_iff_exists.mp s4
    have n1 := List.nodup_append.mp (tick_spec s4).1
    have eD : D.map (edge (T.plug M X)) = D.map (edge T.rest) :=
      List.map_congr_left fun x hx => plug_left (hD x hx)
    rw [List.map_append, eD, List.map_map]
    have eg : ∀ a ∈ g, (edge (T.plug M X) ∘ ι) a = T.name M (edge X a) := fun a ha => plug_right (hg a ha)
    have inend : ∀ a ∈ g, edge X a < 4 → edge X a ∈ (leaving o₁ o₂).map (across.getD · 0) := fun a ha h4 => by
      rw [(leaving_spec c o₁ o₂ _ h4).2, ← hX.ends _ (hg a ha) h4, g3 a ha]
    have n1' : (((leaving o₁ o₂).map (across.getD · 0)).map T.end').Nodup := by rw [List.map_map]; exact n1.1
    refine List.nodup_append.mpr ⟨?_, n1.2.1, ?_⟩
    · have ng : g.Nodup := (List.nodup_append.mp (g2.nodup_iff.mpr List.nodup_range)).1
      refine List.pairwise_map.mpr (ng.imp_of_mem ?_)
      intro a b ha hb hne he
      rw [eg a ha, eg b hb] at he
      simp only [Temp.name] at he
      have same : edge X a = edge X b → False := fun h => by
        have := hX.mates a (hg a ha) b (hg b hb) hne h
        have := congrArg (·.2) this
        simp only [opp, g3 a ha, g3 b hb] at this; contradiction
      split at he
      · next h4 =>
        split at he
        · next h4' =>
          have inj : ∀ x ∈ (leaving o₁ o₂).map (across.getD · 0), ∀ y ∈ (leaving o₁ o₂).map (across.getD · 0),
              T.end' x = T.end' y → x = y := by
            intro x hx y hy hxy
            refine Classical.byContradiction fun hn => ?_
            obtain ⟨u, v, w, h⟩ : ∃ u v, ∃ _ : u ≠ v, (leaving o₁ o₂).map (across.getD · 0) = [u, v] :=
              ⟨_, _, by have := (leaving_nodup o₁ o₂).2.1; simpa [leaving] using this, rfl⟩
            rw [h] at hx hy n1'
            simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton] at n1'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact hn rfl
            · exact n1'.1 hxy
            · exact n1'.1 hxy.symm
            · exact hn rfl
          exact same (inj _ (inend a ha h4) _ (inend b hb h4') he)
        · have := ends4 (edge X a); omega
      · split at he
        · have := ends4 (edge X b); omega
        · exact same (by omega)
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      rw [eg a ha] at hxy
      by_cases h4 : edge X a < 4
      · refine n1.2.2 (T.end' (edge X a)) ?_ y hy (by rw [← hxy, Temp.name, if_pos h4])
        obtain ⟨e, he, h⟩ := List.mem_map.mp (inend a ha h4)
        exact List.mem_map.mpr ⟨e, he, by rw [← h]⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
        have := tR _ (edge_mem (d := T.rest) (s := s) (by have := hD s hs; omega))
        rw [Temp.name, if_neg h4] at hxy; omega
  · rw [List.length_append, List.length_map, j1, plug_length]; omega
  · rw [plug_length, List.flatten_append, filled_flatten, range_two]
    refine List.Perm.trans ?_ List.perm_append_comm
    refine ((filled_perm _ _ _).append_right _).trans ?_
    rw [List.append_assoc]
    exact (j2.map _).append ((((j2.flatMap_right _).trans (out_all _ hX.tangle)).append_right _).trans pF)
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
      exact Cyc.fill (fun a b h => hop_walk (fun e he => (hK.face e he).1) w3 h) (j3 j hj)
    · have lt : ∀ s ∈ f, s < 4 * T.rest.length := fun s hs => List.mem_range.mp
        (pF.mem_iff.mp (List.mem_append_right _ (List.mem_flatten.mpr ⟨f, hf, hs⟩)))
      refine ((goes_cyc lt).mp (w5 f hf)).mono fun a ha b hb h => ?_
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨by rw [plug_length]; omega, by rw [plug_length]; omega, ?_, h4⟩
      rw [plug_left (round_lt h1), plug_left h2, h3]

theorem glue {K : Kind} (hK : K.Fine) {T : Temp} {M : Nat} {W : Ways} {X : Diagram} (hW : W.seals K T M = true)
    {c o₁ o₂ : Bool} {zb : Bits} (hX : Fitting K X c o₁ o₂ zb) :
    Good (T.plug M X) (W.tints T.rest.length c o₁ o₂ ++ zb) := (glue_walk hK hW hX).1

theorem glue_knot {K : Kind} (hK : K.Fine) {T : Temp} {M : Nat} {W : Ways} {X : Diagram} (hW : W.seals K T M = true)
    {c o₁ o₂ : Bool} {zb : Bits} (hX : Fitting K X c o₁ o₂ zb) : IsKnot (T.plug M X) :=
  ⟨_, glue_walk hK hW hX⟩

end KnotCert
