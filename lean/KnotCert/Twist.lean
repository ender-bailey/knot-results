import KnotCert.Rule

/-!
# Twisting a tangle

`twist u X` adds one crossing to the right of `X`. This lowers the slope by 1, or raises it by 1 if `u` is `false`. It does
not change the knot `tie X`, and it keeps every template of the kind `around` a knot diagram. So one tangle gives infinitely
many knots, and the bound of `Rule.lean` holds for all of them from some point on.
-/

namespace KnotCert

/-- One more crossing to the right of the tangle. -/
def twist (u : Bool) (X : Diagram) : Diagram := Temp.plug ⟨[col u 4 2 3 5], 0, 1, 4, 5⟩ 6 X

/-- `k` more crossings of one type. -/
def twists (u : Bool) (X : Diagram) : Nat → Diagram
  | 0 => X
  | k + 1 => twist u (twists u X k)

/-- The tangle with `n` twists beside it, so that the slope goes up by `n`. -/
def beside (X : Diagram) : Int → Diagram
  | .ofNat k => twists false X k
  | .negSucc k => twists true X (k + 1)

/-- The template with the new crossing beside its gap. -/
def Temp.twisted (u : Bool) (T : Temp) (M : Nat) : Temp :=
  ⟨T.rest ++ [col u (M + 4) T.r T.t (M + 5)], T.l, T.h, M + 4, M + 5⟩

theorem name_twist (u : Bool) (x : Nat) : Temp.name ⟨[col u 4 2 3 5], 0, 1, 4, 5⟩ 6 x =
    if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 4 else if x = 3 then 5 else 6 + x := by
  match x with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | x + 4 => simp only [Temp.name]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem name_inj (u : Bool) (x y : Nat) (h : Temp.name ⟨[col u 4 2 3 5], 0, 1, 4, 5⟩ 6 x = Temp.name ⟨[col u 4 2 3 5], 0, 1, 4, 5⟩ 6 y) :
    x = y := by
  rw [name_twist, name_twist] at h
  repeat' split at h
  all_goals omega

theorem plug_twist (u : Bool) (T : Temp) (M : Nat) (X : Diagram) : T.plug M (twist u X) = (T.twisted u M).plug (M + 6) X := by
  have e : T.name M ∘ Temp.name ⟨[col u 4 2 3 5], 0, 1, 4, 5⟩ 6 = (T.twisted u M).name (M + 6) := by
    funext x
    simp only [Function.comp, Temp.name]
    split
    · match x with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => rfl
    · rw [if_neg (by omega)]; omega
  rw [Temp.plug, twist, Temp.plug, mapLabels_append, mapLabels_comp, e, Temp.plug, Temp.twisted, List.append_assoc]
  cases u <;> rfl

theorem twist_tangle (u : Bool) {X : Diagram} (h : IsTangle X) : IsTangle (twist u X) := by
  let f := Temp.name ⟨[col u 4 2 3 5], 0, 1, 4, 5⟩ 6
  have hl : (labels (twist u X)).Perm ([4, 2, 3, 5] ++ (labels X).map f) := by
    have h1 : labels (twist u X) = labels [col u 4 2 3 5] ++ (labels X).map f := by
      rw [← labels_map]; show labels (col u 4 2 3 5 :: mapLabels f X) = _
      cases u <;> rfl
    rw [h1]; refine List.Perm.append_right _ ?_
    cases u <;> decide
  have fv : ∀ x, f x = if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 4 else if x = 3 then 5 else 6 + x := name_twist u
  have inj : ∀ x y, f x = f y → x = y := name_inj u
  have cnt : ∀ x, ((labels X).map f).count (f x) = (labels X).count x := fun x => by
    rw [List.count, List.countP_map, List.count]
    refine List.countP_congr fun y _ => ?_
    simp only [Function.comp, beq_iff_eq]
    exact ⟨inj y x, fun h => by rw [h]⟩
  have none : ∀ n, (∀ x, f x ≠ n) → ((labels X).map f).count n = 0 := fun n hn =>
    List.count_eq_zero_of_not_mem fun h => by obtain ⟨x, _, hx⟩ := List.mem_map.mp h; exact hn x hx
  constructor
  · intro e he
    rw [hl.count_eq, List.count_append]
    have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · have := cnt 0; rw [h.ends 0 (by omega)] at this; rw [show f 0 = 0 from rfl] at this; rw [this]; rfl
    · have := cnt 1; rw [h.ends 1 (by omega)] at this; rw [show f 1 = 1 from rfl] at this; rw [this]; rfl
    · rw [none 2 fun x => by rw [fv]; repeat' split
                             all_goals omega]; rfl
    · rw [none 3 fun x => by rw [fv]; repeat' split
                             all_goals omega]; rfl
  · intro x hx h4
    rw [hl.mem_iff] at hx
    rw [hl.count_eq, List.count_append]
    by_cases h' : x = 4 ∨ x = 5
    · rcases h' with rfl | rfl
      · have := cnt 2; rw [h.ends 2 (by omega)] at this; rw [show f 2 = 4 from rfl] at this; rw [this]; rfl
      · have := cnt 3; rw [h.ends 3 (by omega)] at this; rw [show f 3 = 5 from rfl] at this; rw [this]; rfl
    · rcases List.mem_append.mp hx with hx | hx
      · simp at hx; omega
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have h5 : 4 ≤ y := by
          rw [fv] at h4 h'; refine Classical.byContradiction fun hn => ?_
          have : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> simp at h4 h'
        rw [cnt, h.inner y hy h5]
        have : f y ∉ [4, 2, 3, 5] := by
          rw [fv, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp; omega
        rw [List.count_eq_zero_of_not_mem this]

/-- A template stays a knot diagram when the tangle in it is twisted. -/
theorem twist_knot {u : Bool} {K : Kind} (hK : K.Fine) {T : Temp} {M : Nat} {X : Diagram} (h1 : T.ways.ok K T M = true)
    (h2 : (T.twisted u M).ways.seals K (T.twisted u M) (M + 6) = true) (hX : IsTangle X) (h : IsKnot (T.plug M X)) :
    IsKnot (T.plug M (twist u X)) := by
  obtain ⟨c, o₁, o₂, zb, f⟩ := split hK h1 hX h
  rw [plug_twist]; exact glue_knot hK h2 f

theorem twist_tie (u : Bool) {X : Diagram} (hX : IsTangle X) (h : IsKnot (tie X)) :
    IsKnot (tie (twist u X)) ∧ Equivalent (tie (twist u X)) (tie X) := by
  refine ⟨twist_knot shut_fine (T := ⟨[], 0, 0, 2, 2⟩) (M := 3) (by decide +kernel) (by cases u <;> decide +kernel) hX h, ?_⟩
  obtain ⟨c, o₁, o₂, zb, f⟩ := tie_fits hX h
  rw [tie, plug_twist]
  refine .trans (plug_step shut_fine (T := Temp.twisted u ⟨[], 0, 0, 2, 2⟩ 3) (T' := ⟨[], 0, 0, 8, 8⟩) (M := 9)
    (W := Temp.ways (Temp.twisted u ⟨[], 0, 0, 2, 2⟩ 3)) (W' := Temp.ways ⟨[], 0, 0, 8, 8⟩) (m := .r1 0 (if u then 1 else 0))
    (by cases u <;> decide +kernel) (by decide +kernel) (by cases u <;> decide +kernel) (by cases u <;> rfl) f) ?_
  exact tie_as (by decide) (by decide) (by decide) (by decide) X

theorem edge_tail (c : Crossing) (d : Diagram) (s : Nat) : edge (c :: d) (4 + s) = edge d s := edge_right [c] d s
theorem endAt_tail (b : Bool × Bool × Bool) (B : Bits) (s : Nat) : endAt (b :: B) (4 + s) = endAt B s := endAt_right [b] B s

theorem twist_slope (u : Bool) {X : Diagram} {N : Rat} (h : Slope X N) :
    Slope (twist u X) (N + if u then -1 else 1) := by
  obtain ⟨bits, z, ⟨b1, b2, b3⟩, hz, ⟨z0, z1, z2, z3⟩, hharm, hzz, hlev⟩ := h
  let f := Temp.name ⟨[col u 4 2 3 5], 0, 1, 4, 5⟩ 6
  have fv : ∀ x, f x = if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 4 else if x = 3 then 5 else 6 + x := name_twist u
  have ht : twist u X = col u 4 2 3 5 :: mapLabels f X := rfl
  have hl : (mapLabels f X).length = X.length := by simp [mapLabels]
  let B : Bits := (u, true, true) :: bits
  have pa : paint (twist u X) B = (paint [col u 4 2 3 5] [(u, true, true)]) ++ (paint X bits).map (·.map f) := by
    rw [ht, ← paint_map]; cases u <;> rfl
  have sp : ∀ y, Space (paint (twist u X) B) y ↔ (y 4 = y 2 ∧ y 3 = y 5) ∧ Space (paint X bits) fun n => y (f n) := fun y => by
    rw [pa, space_append, space_map]
    cases u <;> simp [Space, paint, col, Coloured.Flat] <;> grind
  have go : ∀ x y, Space (paint (twist u X) B) x → Space (paint (twist u X) B) y → goeritz (paint (twist u X) B) x y =
      (if u then 1 else -1) * ((x 4 - x 3) * (y 4 - y 3)) +
      goeritz (paint X bits) (fun n => x (f n)) (fun n => y (f n)) := fun x y hx hy => by
    obtain ⟨⟨x1, x2⟩, _⟩ := (sp x).mp hx
    obtain ⟨⟨y1, y2⟩, _⟩ := (sp y).mp hy
    rw [pa, goeritz_append, goeritz_map]
    cases u <;> simp [goeritz, paint, col, Coloured.term, Coloured.sign] <;> grind
  let z' : Vec := fun n => if n = 0 ∨ n = 4 ∨ n = 2 then 1 else if n < 6 then 0 else z (n - 6)
  have hz' : (fun n => z' (f n)) = z := by
    funext x
    match x with
    | 0 => exact z0.symm
    | 1 => exact z1.symm
    | 2 => exact z2.symm
    | 3 => exact z3.symm
    | x + 4 =>
      show z' (6 + (x + 4)) = _
      simp only [z']; rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
  have sz : Space (paint (twist u X) B) z' := by rw [sp, hz']; exact ⟨⟨rfl, rfl⟩, hz⟩
  refine ⟨B, z', ⟨by simp [ht, B, hl, b1], ?_, ?_⟩, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · -- both ends of an edge
    rw [ht, List.length_cons, hl]
    have eX : ∀ s < 4 * X.length, edge (mapLabels f X) s = f (edge X s) := fun s hs => edge_map f (by omega)
    have inj : ∀ x y, f x = f y → x = y := name_inj u
    have two : ∀ t < 4 * X.length, f (edge X t) ≠ 2 ∧ f (edge X t) ≠ 3 := fun t _ => by
      rw [fv]; constructor <;> repeat' split
      all_goals omega
    have cross : ∀ s < 4, ∀ t < 4 * X.length, edge (col u 4 2 3 5 :: mapLabels f X) s = f (edge X t) →
        (endAt bits t).1 = !(endAt B s).1 := by
      intro s hs t ht' he
      obtain ⟨n2, n3⟩ := two t ht'
      have h4 : f (edge X t) = 4 → (endAt bits t).1 = false := fun h => by
        rw [b3 t ht' (by rw [inj _ 2 h]; omega), inj _ 2 h]; rfl
      have h5 : f (edge X t) = 5 → (endAt bits t).1 = true := fun h => by
        rw [b3 t ht' (by rw [inj _ 3 h]; omega), inj _ 3 h]; rfl
      have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
      cases u <;> rcases this with rfl | rfl | rfl | rfl <;>
        first | exact absurd he.symm n2 | exact absurd he.symm n3 | exact h4 he.symm | exact h5 he.symm
    intro s hs t ht' hne he
    by_cases h1 : s < 4 <;> by_cases h2 : t < 4
    · have h1 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
      have h2 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      cases u <;> rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | exact absurd he (by simp [edge, col])
    · obtain ⟨t, rfl⟩ : ∃ u, t = 4 + u := ⟨t - 4, by omega⟩
      rw [edge_tail, eX t (by omega)] at he
      rw [endAt_tail]; exact cross s h1 t (by omega) he
    · obtain ⟨s, rfl⟩ : ∃ u, s = 4 + u := ⟨s - 4, by omega⟩
      rw [edge_tail, eX s (by omega)] at he
      rw [endAt_tail, cross t h2 s (by omega) he.symm, Bool.not_not]
    · obtain ⟨s, rfl⟩ : ∃ u, s = 4 + u := ⟨s - 4, by omega⟩
      obtain ⟨t, rfl⟩ : ∃ u, t = 4 + u := ⟨t - 4, by omega⟩
      rw [edge_tail, edge_tail, eX s (by omega), eX t (by omega)] at he
      rw [endAt_tail, endAt_tail]; exact b2 s (by omega) t (by omega) (by omega) (inj _ _ he)
  · rw [ht, List.length_cons, hl]
    intro s hs he
    by_cases h1 : s < 4
    · have h1 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
      cases u <;> rcases h1 with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd he (by simp [edge, col])
    · obtain ⟨s, rfl⟩ : ∃ u, s = 4 + u := ⟨s - 4, by omega⟩
      rw [edge_tail, edge_map f (by omega)] at he ⊢
      rw [endAt_tail]
      have : edge X s = 0 ∨ edge X s = 1 := by rw [fv] at he; repeat' split at he
                                               all_goals omega
      rcases this with h | h <;> rw [b3 s (by omega) (by omega), h] <;> rfl
  · exact sz
  · intro y hy hy01
    obtain ⟨⟨y1, y2⟩, y3⟩ := (sp y).mp hy
    have h1 : y 0 = y 4 := (hlev _ y3).1
    have h2 : y 1 = y 5 := (hlev _ y3).2
    rw [go _ _ sz hy, hz', hharm _ y3 hy01, show y 4 - y 3 = 0 by grind]; grind
  · rw [go _ _ sz sz, hz', hzz, show z' 4 = 1 from rfl, show z' 3 = 0 from rfl]; cases u <;> simp <;> grind
  · intro y hy
    obtain ⟨⟨y1, y2⟩, y3⟩ := (sp y).mp hy
    have h1 : y 0 = y 4 := (hlev _ y3).1
    have h2 : y 1 = y 5 := (hlev _ y3).2
    exact ⟨by grind, by grind⟩

/-- Everything that a tangle passes on to its twists. -/
structure Seed (T : Temp) (M : Nat) (X : Diagram) (N : Rat) : Prop where
  tangle : IsTangle X
  knot : IsKnot (T.plug M X)
  tied : IsKnot (tie X)
  free : Unknots (tie X) 0
  slope : Slope X N

/-- What a template has to satisfy to keep up with the twists. -/
def Temp.winds (T : Temp) (M : Nat) : Bool :=
  T.ways.ok around T M && [true, false].all fun u => (T.twisted u M).ways.seals around (T.twisted u M) (M + 6)

theorem Seed.twist {T : Temp} {M : Nat} (hT : T.winds M = true) (u : Bool) {X : Diagram} {N : Rat} (h : Seed T M X N) :
    Seed T M (KnotCert.twist u X) (N + if u then -1 else 1) := by
  simp only [Temp.winds, Bool.and_eq_true] at hT
  have ht := twist_tie u h.tangle h.tied
  exact ⟨twist_tangle u h.tangle, twist_knot around_fine hT.1 (List.all_eq_true.mp hT.2 u (by cases u <;> simp)) h.tangle h.knot,
    ht.1, .equivalent ht.2 h.free, twist_slope u h.slope⟩

theorem Seed.twists {T : Temp} {M : Nat} (hT : T.winds M = true) (u : Bool) {X : Diagram} {N : Rat} (h : Seed T M X N) :
    ∀ k : Nat, Seed T M (KnotCert.twists u X k) (N + if u then -(k : Rat) else k)
  | 0 => by
    have : N + (if u then -((0 : Nat) : Rat) else ((0 : Nat) : Rat)) = N := by cases u <;> simp <;> grind
    rw [this]; exact h
  | k + 1 => by
    have : N + (if u then -((k + 1 : Nat) : Rat) else ((k + 1 : Nat) : Rat)) =
        N + (if u then -(k : Rat) else k) + if u then -1 else 1 := by
      have : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add]; rfl
      rw [this]; cases u <;> simp <;> grind
    rw [this]; exact (Seed.twists hT u h k).twist hT u

theorem Seed.beside {T : Temp} {M : Nat} (hT : T.winds M = true) {X : Diagram} {N : Int} (h : Seed T M X N) :
    ∀ n : Int, Seed T M (KnotCert.beside X n) (N + n : Int)
  | .ofNat k => by
    have := h.twists hT false k
    rwa [show ((N : Rat) + if false = true then -(k : Rat) else k) = ((N + Int.ofNat k : Int) : Rat) by
      rw [Rat.intCast_add]; rfl] at this
  | .negSucc k => by
    have := h.twists hT true (k + 1)
    rwa [show ((N : Rat) + if true = true then -((k + 1 : Nat) : Rat) else ((k + 1 : Nat) : Rat)) = ((N + Int.negSucc k : Int) : Rat) by
      rw [Rat.intCast_add, Int.negSucc_eq, Rat.intCast_neg]; rfl] at this

end KnotCert
