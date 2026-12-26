import KnotCert.Seal

/-!
# What a tangle needs

`Fitting K X ..` says what the tangle `X` has to satisfy, without a template. `split` shows that it holds as
soon as one template of the kind `K` with `X` in the gap is a planar knot diagram.
-/

namespace KnotCert

/-- Colour and direction at the four ends, as seen from the tangle. -/
def tone (c o₁ o₂ : Bool) : Nat → Bool × Bool
  | 0 => (true, o₁)
  | 1 => (false, !o₁)
  | 2 => (!c, o₂)
  | _ => (c, !o₂)

structure Fitting (K : Kind) (X : Diagram) (c o₁ o₂ : Bool) (zb : Bits) : Prop where
  tangle : IsTangle X
  len : zb.length = X.length
  tone_in : c ∈ K.tones
  walk : ∃ g, Cyc (Hops 2 across X) g ∧ (g ++ g.map (round · 2)).Perm (List.range (4 * X.length)) ∧
    ∀ s ∈ g, (endAt zb s).2 = true
  mates : ∀ s < 4 * X.length, ∀ t < 4 * X.length, s ≠ t → edge X s = edge X t → endAt zb t = opp (endAt zb s)
  ends : ∀ s < 4 * X.length, edge X s < 4 → endAt zb s = tone c o₁ o₂ (edge X s)
  faces : ∃ G : List (List Nat), G.length = X.length + K.faces ∧ G.flatten.Perm (List.range (4 * X.length)) ∧
    ∀ f ∈ G, Cyc (Hops 1 K.face X) f

/-! ## Detours, all together -/

theorem perm_of_sub {A B : List Nat} (h1 : A.Nodup) (h2 : ∀ x ∈ A, x ∈ B) (h3 : B.length ≤ A.length) : A.Perm B := by
  induction A generalizing B with
  | nil => simp at h3; subst h3; exact .refl _
  | cons a A ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp h1
    have ha := h2 a (by simp)
    have p := List.perm_cons_erase ha
    refine ((ih (B := B.erase a) n2 (fun x hx => ?_) ?_).cons a).trans p.symm
    · have hne : x ≠ a := fun h => n1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (h2 x (List.mem_cons_of_mem _ hx))
    · rw [List.length_erase_of_mem ha]; simp only [List.length_cons] at h3; omega

theorem nodup_map {f : Nat → Nat} (hf : ∀ a b, f a = f b → a = b) {L : List Nat} (h : L.Nodup) : (L.map f).Nodup :=
  List.pairwise_map.mpr (h.imp fun hne he => hne (hf _ _ he))

theorem round_perm (n k : Nat) : ((List.range (4 * n)).map (round · k)).Perm (List.range (4 * n)) :=
  perm_of_sub (nodup_map (fun _ _ => round_inj) List.nodup_range) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (round_lt (List.mem_range.mp hy))) (by simp)

theorem IsTangle.outer {X : Diagram} (h : IsTangle X) : ((labels X).filter (· < 4)).Perm [0, 1, 2, 3] := by
  refine List.perm_iff_count.mpr fun x => ?_
  by_cases hx : x < 4
  · rw [List.count_filter (by simpa using hx), h.ends x hx]
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · rw [List.count_eq_zero_of_not_mem (by simp; omega), List.count_eq_zero_of_not_mem (by simp; omega)]

theorem out_flat {k : Nat} {D : List (List Nat)} {X : Diagram} : ∀ (L : List Nat),
    L.flatMap (out k D X) = ((L.map fun a => edge X (round a k)).filter (· < 4)).flatMap (D.getD · [])
  | [] => rfl
  | a :: L => by
    rw [List.flatMap_cons, List.map_cons, out_flat L]
    by_cases h : edge X (round a k) < 4
    · rw [List.filter_cons_of_pos (by simpa using h), List.flatMap_cons, out, if_pos h]
    · rw [List.filter_cons_of_neg (by simpa using h), out, if_neg h]; rfl

theorem out_all {k : Nat} (D : List (List Nat)) {X : Diagram} (hX : IsTangle X) :
    ((List.range (4 * X.length)).flatMap (out k D X)).Perm ((List.range 4).flatMap (D.getD · [])) := by
  rw [out_flat]
  refine List.Perm.flatMap_right _ (List.Perm.trans (List.Perm.filter _ ?_) hX.outer)
  rw [← range_places X, show (List.range (4 * X.length)).map (fun a => edge X (round a k)) =
    ((List.range (4 * X.length)).map (round · k)).map (edge X) by rw [List.map_map]; rfl]
  exact (round_perm _ _).map _

theorem filled_perm (i : Nat → Nat) (D : Nat → List Nat) (g : List Nat) :
    (filled i D g).Perm (g.map i ++ g.flatMap D) := by
  induction g with
  | nil => exact .refl _
  | cons a g ih =>
    simp only [filled, List.flatMap_cons, List.map_cons, List.cons_append] at ih ⊢
    refine List.Perm.cons _ ?_
    refine (ih.append_left _).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem filled_flatten (i : Nat → Nat) (D : Nat → List Nat) (G : List (List Nat)) :
    (G.map (filled i D)).flatten = filled i D G.flatten := by
  induction G with
  | nil => rfl
  | cons f G ih => rw [List.map_cons, List.flatten_cons, List.flatten_cons, ih]; simp [filled]

theorem range_two (n m : Nat) : List.range (4 * (n + m)) = List.range (4 * n) ++ (List.range (4 * m)).map (4 * n + ·) := by
  rw [Nat.mul_add, List.range_add]

theorem perm_map_inj {n : Nat} {A B : List Nat} (h : (A.map (n + ·)).Perm (B.map (n + ·))) : A.Perm B := by
  have := h.map (· - n)
  simpa [List.map_map, Function.comp_def] using this

/-! ## Colours and directions along the way -/

theorem Good.step_dir {d : Diagram} {bits : Bits} (G : Good d bits) {s t : Nat} (h : Leads 2 d s t) :
    (endAt bits t).2 = (endAt bits s).2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [(G.mates (round_lt h1) h2 h4 h3).1, endAt_two]; simp [opp]

theorem Good.step_colour {d : Diagram} {bits : Bits} (G : Good d bits) {s t : Nat} (h : Leads 1 d s t) :
    (endAt bits t).1 = (endAt bits s).1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [(G.mates (round_lt h1) h2 h4 h3).1]; simp [opp, endAt_one]

theorem Ways.ok_spec {K : Kind} {T : Temp} {M : Nat} {W : Ways} (h : W.ok K T M = true) : T.below M = true ∧
    (∀ e < 4, passes 2 T.rest (T.end' e) none (W.strands.getD e []) (T.end' (across.getD e 0)) = true) ∧
    (∀ e < 4, passes 1 T.rest (T.end' e) none (W.sides.getD e []) (T.end' (K.face.getD e 0)) = true) ∧
    tick ((List.range 4).flatMap (W.sides.getD · []) ++ W.closed.flatten) 0 = some (2 ^ (4 * T.rest.length) - 1) ∧
    (∀ f ∈ W.closed, goesRound T.rest (f.headD 0) f = true) ∧ W.closed.length + K.faces = T.rest.length + 2 := by
  simp only [Ways.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hl : ∀ x ∈ labels T.rest, x < 256 := fun x hx => by have := (Temp.below_iff.mp h1).1 x hx; omega
  refine ⟨h1, fun e he => passes_of_quick hl (h2 e he).1, fun e he => passes_of_quick hl (h2 e he).2, h3, fun f hf => ?_, h5⟩
  have lt : ∀ s ∈ f, s < 4 * T.rest.length := fun s hs => List.mem_range.mp
    ((tick_range h3).mem_iff.mp (List.mem_append_right _ (List.mem_flatten.mpr ⟨f, hf, hs⟩)))
  have := h4 f hf
  cases f with
  | nil => simp [turnsRound] at this
  | cons x f => exact turns_goes hl (lt x (by simp)) lt this

/-- What we need of a kind: every face goes on to an end of the other colour. -/
structure Kind.Fine (K : Kind) : Prop where
  face : ∀ e < 4, K.face.getD e 0 < 4 ∧ K.face.getD e 0 ≠ e
  tones : ∀ a b c d : Bool, (∀ e < 4, [a, b, c, d].getD (K.face.getD e 0) false = ![a, b, c, d].getD e false) →
    a = true → b = false ∧ c = !d ∧ d ∈ K.tones

theorem around_fine : around.Fine := ⟨by decide, by decide⟩
theorem shut_fine : shut.Fine := ⟨by decide, by decide⟩

theorem gather {S Sz : Nat → Nat → Prop} {D P : Nat → Prop} {i : Nat → Nat} {det : Nat → List Nat}
    (H : Detours S Sz D P i det) : ∀ {A : List (List Nat)}, (∀ f ∈ A, Cyc S f ∧ ∃ z, D z ∧ i z ∈ f) →
    ∃ G : List (List Nat), G.length = A.length ∧ (∀ g ∈ G, Cyc Sz g ∧ ∀ a ∈ g, D a) ∧
      (filled i det G.flatten).Perm A.flatten
  | [], _ => ⟨[], rfl, by simp, .refl _⟩
  | f :: A, h => by
    obtain ⟨h1, z, hz, hm⟩ := h f (by simp)
    obtain ⟨g, g1, g2, g3⟩ := H.cyc h1 hz hm
    obtain ⟨G, h2, h3, h4⟩ := gather H (A := A) fun f hf => h f (List.mem_cons_of_mem _ hf)
    refine ⟨g :: G, by simp [h2], fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨g1, g3⟩
      · exact h3 x hx
    · rw [List.flatten_cons, List.flatten_cons, filled, List.flatMap_append]; exact g2.append h4

theorem keep_right {n m : Nat} {L D : List Nat} {g : List Nat} (h : (g.map (4 * n + ·) ++ D ++ L).Perm (List.range (4 * (n + m))))
    (hD : ∀ x ∈ D, x < 4 * n) (hL : ∀ x ∈ L, x < 4 * n) : g.Perm (List.range (4 * m)) := by
  have low : ∀ {A : List Nat}, (∀ x ∈ A, x < 4 * n) → A.filter (4 * n ≤ ·) = [] := fun h =>
    List.filter_eq_nil_iff.mpr fun x hx => by have := h x hx; simp; omega
  have high : ∀ A : List Nat, (A.map (4 * n + ·)).filter (4 * n ≤ ·) = A.map (4 * n + ·) := fun A =>
    List.filter_eq_self.mpr fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; simp
  have := h.filter (4 * n ≤ ·)
  rw [range_two, List.filter_append, List.filter_append, List.filter_append, high, high, low hD, low hL,
    low fun x hx => List.mem_range.mp hx, List.append_nil, List.append_nil, List.nil_append] at this
  exact perm_map_inj this

theorem out_lt {k : Nat} {T : Temp} {X : Diagram} {next : List Nat} {D : List (List Nat)}
    (hD : ∀ e < 4, passes k T.rest (T.end' e) none (D.getD e []) (T.end' (next.getD e 0)) = true) {a x : Nat}
    (hx : x ∈ out k D X a) : x < 4 * T.rest.length := by
  simp only [out] at hx
  split at hx
  · next he => exact passes_lt (hD _ he) x hx
  · simp at hx

/-- The faces of a planar knot diagram, cut down to the tangle. -/
theorem split_faces {K : Kind} (hK : K.Fine) {T : Temp} {M : Nat} {W : Ways} {X : Diagram} (hW : W.ok K T M = true)
    (hX : IsTangle X) {bits : Bits} (G : Good (T.plug M X) bits) :
    ∃ G : List (List Nat), G.length = X.length + K.faces ∧ G.flatten.Perm (List.range (4 * X.length)) ∧
      ∀ f ∈ G, Cyc (Hops 1 K.face X) f := by
  obtain ⟨w1, _, w3, w4, w5, w6⟩ := Ways.ok_spec hW
  have H := hop_detours (k := 1) G hX hK.face w3
  obtain ⟨F, f1, f2, f3⟩ := G.faces
  rw [plug_length] at f1 f2
  have hlt : ∀ f ∈ F, ∀ s ∈ f, s < 4 * (T.plug M X).length := fun f hf s hs => by
    have := flatten_lt f2 hf hs; rw [plug_length]; omega
  have hcyc : ∀ f ∈ F, Cyc (Leads 1 (T.plug M X)) f := fun f hf => (goes_cyc (hlt f hf)).mp (f3 f hf)
  -- the faces that meet the tangle, and the others
  let meets : List Nat → Bool := fun f => f.any (4 * T.rest.length ≤ ·)
  let A := F.filter meets
  let B := F.filter fun f => !meets f
  have pAB : (A ++ B).Perm F := List.filter_append_perm _ _
  obtain ⟨J, j1, j2, j3⟩ := gather H (A := A) fun f hf => by
    obtain ⟨hf, hm⟩ := List.mem_filter.mp hf
    simp only [meets, List.any_eq_true, decide_eq_true_eq] at hm
    obtain ⟨s, hs, hsm⟩ := hm
    have := hlt f hf s hs
    rw [plug_length] at this
    exact ⟨hcyc f hf, s - 4 * T.rest.length, by omega, by
      rwa [show 4 * T.rest.length + (s - 4 * T.rest.length) = s by omega]⟩
  have hB : ∀ x ∈ B.flatten, x < 4 * T.rest.length := by
    intro x hx
    obtain ⟨f, hf, hxf⟩ := List.mem_flatten.mp hx
    obtain ⟨_, hm⟩ := List.mem_filter.mp hf
    simp only [meets, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hm
    have := hm x hxf; omega
  have p1 : (J.flatten.map (4 * T.rest.length + ·) ++ J.flatten.flatMap (out 1 W.sides X) ++ B.flatten).Perm
      (List.range (4 * (T.rest.length + X.length))) := by
    refine ((filled_perm _ _ _).symm.trans j3 |>.append_right _).trans ?_
    rw [← List.flatten_append]
    exact pAB.flatten.trans f2
  have hO : ∀ x ∈ J.flatten.flatMap (out 1 W.sides X), x < 4 * T.rest.length := fun x hx => by
    obtain ⟨a, _, hx⟩ := List.mem_flatMap.mp hx
    exact out_lt w3 hx
  have p2 := keep_right p1 hO hB
  refine ⟨J, ?_, p2, fun f hf => (j2 f hf).1⟩
  -- the faces that never meet the tangle are the closed ones of the template
  have pc := tick_range w4
  have p3 : ((List.range (4 * X.length)).map (4 * T.rest.length + ·) ++ (List.range 4).flatMap (W.sides.getD · []) ++
      B.flatten).Perm (List.range (4 * T.rest.length) ++ (List.range (4 * X.length)).map (4 * T.rest.length + ·)) := by
    rw [← range_two]
    refine List.Perm.trans ?_ p1
    exact (((p2.map _).append ((p2.flatMap_right _).trans (out_all _ hX))).append_right _).symm
  have p4 : B.flatten.Perm W.closed.flatten := by
    rw [List.append_assoc] at p3
    have := (List.perm_append_left_iff _).mp (p3.trans List.perm_append_comm)
    exact (List.perm_append_left_iff _).mp (this.trans pc.symm)
  have hBF : ∀ f ∈ B, Cyc (Leads 1 (T.plug M X)) f := fun f hf => hcyc f (List.mem_filter.mp hf).1
  have hC : ∀ f ∈ W.closed, Cyc (Leads 1 (T.plug M X)) f := fun f hf => by
    have lt : ∀ s ∈ f, s < 4 * T.rest.length := fun s hs => List.mem_range.mp
      (pc.mem_iff.mp (List.mem_append_right _ (List.mem_flatten.mpr ⟨f, hf, hs⟩)))
    refine ((goes_cyc lt).mp (w5 f hf)).mono fun a ha b hb h => ?_
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨by rw [plug_length]; omega, by rw [plug_length]; omega, ?_, h4⟩
    rw [plug_left (round_lt h1), plug_left h2, h3]
  have nB : B.flatten.Nodup := by
    have := p1.nodup_iff.mpr List.nodup_range
    exact (List.nodup_append.mp this).2.1
  have := cycles_count (G.det 1) hBF hC nB p4
  have := pAB.length_eq
  rw [List.length_append] at this
  omega

theorem across_fine : ∀ e < 4, across.getD e 0 < 4 ∧ across.getD e 0 ≠ e := by decide

/-- The walk along the knot, cut down to the tangle. -/
theorem split_walk {K : Kind} {T : Temp} {M : Nat} {W : Ways} {X : Diagram} (hW : W.ok K T M = true)
    (hX : IsTangle X) {bits : Bits} (G : Good (T.plug M X) bits) {V : List Nat} (v1 : Cyc (Leads 2 (T.plug M X)) V)
    (v2 : (V ++ V.map (round · 2)).Perm (List.range (4 * (T.plug M X).length))) :
    ∃ g, Cyc (Hops 2 across X) g ∧ (g ++ g.map (round · 2)).Perm (List.range (4 * X.length)) ∧
      ∀ a ∈ g, 4 * T.rest.length + a ∈ V := by
  obtain ⟨w1, w2, _⟩ := Ways.ok_spec hW
  have H := hop_detours (k := 2) G hX across_fine w2
  rw [plug_length] at v2
  obtain ⟨s, hs, _⟩ := hX.place (e := 0) (by omega)
  obtain ⟨z, hz, hm⟩ : ∃ z, z < 4 * X.length ∧ 4 * T.rest.length + z ∈ V := by
    have : 4 * T.rest.length + s ∈ V ++ V.map (round · 2) := v2.mem_iff.mpr (List.mem_range.mpr (by omega))
    rcases List.mem_append.mp this with h | h
    · exact ⟨s, hs, h⟩
    · obtain ⟨t, ht, h⟩ := List.mem_map.mp h
      have : t = 4 * T.rest.length + round s 2 := by
        rw [← round_add]; apply round_inj (k := 2); rw [h, round_round]; exact (round_four _).symm
      exact ⟨round s 2, round_lt hs, this ▸ ht⟩
  obtain ⟨g, g1, g2, g3⟩ := H.cyc v1 hz hm
  have p1 := (filled_perm _ _ _).symm.trans g2
  have p2 : ((g ++ g.map (round · 2)).map (4 * T.rest.length + ·) ++ (g.flatMap (out 2 W.strands X)) ++
      (g.flatMap (out 2 W.strands X)).map (round · 2)).Perm (List.range (4 * (T.rest.length + X.length))) := by
    refine List.Perm.trans ?_ ((p1.append (p1.map (round · 2))).trans v2)
    have : (g.map (4 * T.rest.length + ·)).map (round · 2) = (g.map (round · 2)).map (4 * T.rest.length + ·) := by
      simp only [List.map_map]; exact List.map_congr_left fun a _ => round_add _ _ _
    rw [List.map_append, List.map_append, this]
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  have hO : ∀ x ∈ g.flatMap (out 2 W.strands X), x < 4 * T.rest.length := fun x hx => by
    obtain ⟨a, _, hx⟩ := List.mem_flatMap.mp hx
    exact out_lt w2 hx
  refine ⟨g, g1, keep_right p2 hO (fun x hx => ?_), fun a ha => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact round_lt (hO y hy)
  · exact p1.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem (f := (4 * T.rest.length + ·)) ha))

theorem split {K : Kind} (hK : K.Fine) {T : Temp} {M : Nat} {W : Ways} {X : Diagram} (hW : W.ok K T M = true)
    (hX : IsTangle X) (hd : IsKnot (T.plug M X)) : ∃ c o₁ o₂ zb, Fitting K X c o₁ o₂ zb := by
  obtain ⟨bits, G, V, v1, v2⟩ := hd
  obtain ⟨g, g1, g2, g3⟩ := split_walk hW hX G v1 v2
  have hF := split_faces hK hW hX G
  obtain ⟨w1, w2, w3, _⟩ := Ways.ok_spec hW
  have hlen := G.len
  rw [plug_length] at hlen
  let n := T.rest.length
  let m := X.length
  have hd : ∀ {s}, s < 4 * m → 4 * n + s < 4 * (T.plug M X).length := fun h => by rw [plug_length]; omega
  let zb₀ := bits.drop n
  have l0 : zb₀.length = m := by simp only [zb₀, List.length_drop]; omega
  have e0 : ∀ s, endAt bits (4 * n + s) = endAt zb₀ s := fun s => by
    have h1 : (bits.take n).length = n := by rw [List.length_take]; omega
    have := endAt_right (bits.take n) zb₀ s
    rwa [h1, List.take_append_drop] at this
  obtain ⟨pl, hpl⟩ : ∃ pl : Nat → Nat, ∀ e < 4, pl e < 4 * m ∧ edge X (pl e) = e :=
    ⟨fun e => if h : e < 4 then (hX.place h).choose else 0, fun e he => by
      simp only [dif_pos he]; exact (hX.place he).choose_spec⟩
  -- the direction is the same all along the walk
  obtain ⟨p, hp⟩ : ∃ p, ∀ a ∈ g, (endAt zb₀ a).2 = p := by
    cases g with
    | nil => exact ⟨true, by simp⟩
    | cons a g =>
      refine ⟨(endAt zb₀ a).2, fun b hb => ?_⟩
      have := v1.keep (P := fun x => (endAt bits x).2 = (endAt zb₀ a).2) (fun x y hxy hx => by rw [G.step_dir hxy, hx])
        (g3 a (by simp)) (by rw [e0]) _ (g3 b hb)
      rwa [e0] at this
  let zb := flipBits (!(endAt zb₀ (pl 0)).1) (!p) zb₀
  have ez : ∀ {s}, s < 4 * m → endAt zb s = ((endAt zb₀ s).1 != !(endAt zb₀ (pl 0)).1, (endAt zb₀ s).2 != !p) :=
    fun h => endAt_flip (by rw [l0]; exact h)
  have oz : ∀ {s t}, s < 4 * m → t < 4 * m → (endAt zb₀ t).1 = !(endAt zb₀ s).1 → (endAt zb t).1 = !(endAt zb s).1 := by
    intro s t hs ht h; rw [ez hs, ez ht, h]; simp
  have oz' : ∀ {s t}, s < 4 * m → t < 4 * m → (endAt zb₀ t).2 = !(endAt zb₀ s).2 → (endAt zb t).2 = !(endAt zb s).2 := by
    intro s t hs ht h; rw [ez hs, ez ht, h]; simp
  have mates : ∀ s < 4 * X.length, ∀ t < 4 * X.length, s ≠ t → edge X s = edge X t → endAt zb t = opp (endAt zb s) := by
    intro s hs t ht hst he
    have := (G.mates (hd hs) (hd ht) (by omega) (by rw [plug_right hs, plug_right ht, he])).1
    rw [e0, e0] at this
    exact Prod.ext (oz hs ht (by rw [this]; rfl)) (oz' hs ht (by rw [this]; rfl))
  -- through the template from one end to the next
  have face : ∀ e < 4, (endAt zb (pl (K.face.getD e 0))).1 = !(endAt zb (pl e)).1 := by
    intro e he
    obtain ⟨h1, h2⟩ := hpl e he
    obtain ⟨h3, h4⟩ := hpl _ (hK.face e he).1
    have hr : round (round (pl e) 3) 1 = pl e := by rw [round_round]; exact round_four _
    have hop : Hops 1 K.face X (round (pl e) 3) (pl (K.face.getD e 0)) :=
      ⟨round_lt h1, h3, fun h => (hK.face e he).2 (by rw [← h4, ← h, hr, h2]), by rw [hr, h2, if_pos he, h4]⟩
    have := ((hop_walk (T := T) (M := M) (fun e he => (hK.face e he).1) w3 hop).keep
      (P := fun x => (endAt bits x).1 = (endAt bits (4 * T.rest.length + round (pl e) 3)).1)
      (fun a b hab ha => by rw [G.step_colour hab, ha]) rfl).1
    refine oz h1 h3 ?_
    have h5 := endAt_one zb₀ (round (pl e) 3)
    rw [hr] at h5
    have e1 := e0 (pl (K.face.getD e 0)); have e2 := e0 (round (pl e) 3)
    rw [show 4 * T.rest.length = 4 * n from rfl, e1, e2] at this
    rw [this, h5]; simp
  have strand : ∀ e < 4, (endAt zb (pl (across.getD e 0))).2 = !(endAt zb (pl e)).2 := by
    intro e he
    obtain ⟨h1, h2⟩ := hpl e he
    obtain ⟨h3, h4⟩ := hpl _ (across_fine e he).1
    have hr : round (round (pl e) 2) 2 = pl e := by rw [round_round]; exact round_four _
    have hop : Hops 2 across X (round (pl e) 2) (pl (across.getD e 0)) :=
      ⟨round_lt h1, h3, fun h => (across_fine e he).2 (by rw [← h4, ← h, hr, h2]), by rw [hr, h2, if_pos he, h4]⟩
    have := ((hop_walk (T := T) (M := M) (fun e he => (across_fine e he).1) w2 hop).keep
      (P := fun x => (endAt bits x).2 = (endAt bits (4 * T.rest.length + round (pl e) 2)).2)
      (fun a b hab ha => by rw [G.step_dir hab, ha]) rfl).1
    refine oz' h1 h3 ?_
    have h5 := congrArg (·.2) (endAt_two zb₀ (round (pl e) 2))
    simp only [hr] at h5
    have e1 := e0 (pl (across.getD e 0)); have e2 := e0 (round (pl e) 2)
    rw [show 4 * T.rest.length = 4 * n from rfl, e1, e2] at this
    rw [this, h5]; simp
  have first : (endAt zb (pl 0)).1 = true := by rw [ez (hpl 0 (by omega)).1]; simp
  have cols := hK.tones (endAt zb (pl 0)).1 (endAt zb (pl 1)).1 (endAt zb (pl 2)).1 (endAt zb (pl 3)).1 (by
    have get : ∀ e < 4, [(endAt zb (pl 0)).1, (endAt zb (pl 1)).1, (endAt zb (pl 2)).1, (endAt zb (pl 3)).1].getD e false =
        (endAt zb (pl e)).1 := by
      intro e he
      have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    intro e he
    rw [get e he, get _ (hK.face e he).1, face e he]) first
  refine ⟨(endAt zb (pl 3)).1, (endAt zb (pl 0)).2, (endAt zb (pl 2)).2, zb, hX, by simp [zb, flipBits, l0, m], cols.2.2,
    ⟨g, g1, g2, fun s hs => ?_⟩, mates, fun s hs he => ?_, hF⟩
  · have : s < 4 * m := List.mem_range.mp (g2.mem_iff.mp (List.mem_append_left _ hs))
    rw [ez this, hp s hs]; simp
  · have hsp : s = pl (edge X s) := hX.one hs (hpl _ he).1 he (hpl _ he).2.symm
    have s0 := strand 0 (by omega); have s2 := strand 2 (by omega)
    have : edge X s = 0 ∨ edge X s = 1 ∨ edge X s = 2 ∨ edge X s = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] at hsp ⊢ <;> rw [hsp]
    · exact Prod.ext first rfl
    · exact Prod.ext cols.1 s0
    · exact Prod.ext cols.2.1 rfl
    · exact Prod.ext rfl s2

end KnotCert
