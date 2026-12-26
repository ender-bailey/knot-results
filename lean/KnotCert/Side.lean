import KnotCert.Arms

/-!
# Tangles side by side

`side X Y` puts the tangle `Y` to the right of the tangle `X`. If both come undone when their ends are joined, so does
`side X Y`, and the slopes add up (`side_slope`). So any row of pieces gives a partner of 5_1 as soon as its slope is small
enough: see `Pile.lean`. The twists of `Twist.lean` are the case where `Y` is one crossing.
-/

namespace KnotCert

def side.name (y : Nat) : Nat := if y = 0 then 4 else if y = 1 then 5 else if y < 4 then y else y + 2

/-- Above all names in `side.name y`. -/
def side.top (Y : Diagram) : Nat := (labels Y).foldl max 4 + 3

/-- `X` on the left and `Y` on the right. They meet in the edges 4 and 5. -/
def side (X Y : Diagram) : Diagram := Temp.plug ⟨mapLabels side.name Y, 0, 1, 4, 5⟩ (side.top Y) X

/-- The template with `Y` to the right of its gap. -/
def Temp.beside (T : Temp) (M : Nat) (Y : Diagram) : Temp :=
  ⟨T.rest ++ mapLabels (T.name M) (mapLabels side.name Y), T.l, T.h, M + 4, M + 5⟩

theorem foldl_max_le : ∀ (L : List Nat) (a : Nat), a ≤ L.foldl max a ∧ ∀ x ∈ L, x ≤ L.foldl max a
  | [], a => ⟨Nat.le_refl a, by simp⟩
  | b :: L, a => by
    obtain ⟨h1, h2⟩ := foldl_max_le L (max a b)
    simp only [List.foldl_cons]
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact h2 x hx

theorem side.top_spec (Y : Diagram) : 7 ≤ side.top Y ∧ ∀ y ∈ labels Y, y + 2 < side.top Y := by
  obtain ⟨h1, h2⟩ := foldl_max_le (labels Y) 4
  simp only [side.top]
  exact ⟨by omega, fun y hy => by have := h2 y hy; omega⟩

theorem plug_side (T : Temp) (M : Nat) (X Y : Diagram) :
    T.plug M (side X Y) = (T.beside M Y).plug (M + side.top Y) X := by
  have h7 := (side.top_spec Y).1
  have e : T.name M ∘ Temp.name ⟨mapLabels side.name Y, 0, 1, 4, 5⟩ (side.top Y) = (T.beside M Y).name (M + side.top Y) := by
    funext x
    simp only [Function.comp, Temp.name]
    split
    · match x with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => rfl
    · rw [if_neg (by omega)]; omega
  rw [Temp.plug, side, Temp.plug, mapLabels_append, mapLabels_comp _ _ X, e, Temp.plug, Temp.beside, List.append_assoc]

/-- The names in the left tangle. -/
def side.left (Y : Diagram) (x : Nat) : Nat :=
  if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 4 else if x = 3 then 5 else side.top Y + x

theorem side.left_eq (Y : Diagram) : Temp.name ⟨mapLabels side.name Y, 0, 1, 4, 5⟩ (side.top Y) = side.left Y := by
  funext x
  match x with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | x + 4 =>
    simp only [Temp.name, side.left]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem side_eq (X Y : Diagram) : side X Y = mapLabels side.name Y ++ mapLabels (side.left Y) X := by
  rw [side, Temp.plug, side.left_eq]

theorem side.name_inj (x y : Nat) (h : side.name x = side.name y) : x = y := by
  simp only [side.name] at h
  repeat' split at h
  all_goals omega

theorem side.left_inj (Y : Diagram) (x y : Nat) (h : side.left Y x = side.left Y y) : x = y := by
  have := (side.top_spec Y).1
  simp only [side.left] at h
  repeat' split at h
  all_goals omega

/-- The two tangles meet in two edges only. -/
theorem side.meet {Y : Diagram} {y x : Nat} (hy : y ∈ labels Y) (h : side.name y = side.left Y x) :
    (y = 0 ∧ x = 2) ∨ (y = 1 ∧ x = 3) := by
  obtain ⟨h7, h⟩ := side.top_spec Y
  have := h y hy
  rename_i h'
  simp only [side.name, side.left] at h'
  repeat' split at h'
  all_goals omega

theorem count_inj {f : Nat → Nat} (hf : ∀ x y, f x = f y → x = y) (L : List Nat) (x : Nat) :
    (L.map f).count (f x) = L.count x := by
  rw [List.count, List.countP_map, List.count]
  refine List.countP_congr fun y _ => ?_
  simp only [Function.comp, beq_iff_eq]
  exact ⟨hf y x, fun h => by rw [h]⟩

theorem count_none {f : Nat → Nat} {L : List Nat} {n : Nat} (h : ∀ x ∈ L, f x ≠ n) : (L.map f).count n = 0 :=
  List.count_eq_zero_of_not_mem fun hn => by obtain ⟨x, hL, hx⟩ := List.mem_map.mp hn; exact h x hL hx

theorem side_tangle {X Y : Diagram} (hX : IsTangle X) (hY : IsTangle Y) : IsTangle (side X Y) := by
  have hl : labels (side X Y) = (labels Y).map side.name ++ (labels X).map (side.left Y) := by
    rw [side_eq, labels_append, labels_map, labels_map]
  have h7 := (side.top_spec Y).1
  have cY := count_inj side.name_inj (labels Y)
  have cX := count_inj (side.left_inj Y) (labels X)
  constructor
  · intro e he
    rw [hl, List.count_append]
    have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [count_none fun x _ => by simp only [side.name]; repeat' split
                                   all_goals omega]
      have := cX 0; rw [hX.ends 0 (by omega)] at this; rw [Nat.zero_add]; exact this
    · rw [count_none fun x _ => by simp only [side.name]; repeat' split
                                   all_goals omega]
      have := cX 1; rw [hX.ends 1 (by omega)] at this; rw [Nat.zero_add]; exact this
    · rw [count_none (L := labels X) fun x _ => by simp only [side.left]; repeat' split
                                                   all_goals omega]
      have := cY 2; rw [hY.ends 2 (by omega)] at this; exact this
    · rw [count_none (L := labels X) fun x _ => by simp only [side.left]; repeat' split
                                                   all_goals omega]
      have := cY 3; rw [hY.ends 3 (by omega)] at this; exact this
  · intro x hx h4
    rw [hl] at hx ⊢
    rw [List.count_append]
    by_cases h' : x = 4 ∨ x = 5
    · rcases h' with rfl | rfl
      · have a := cY 0; have b := cX 2; rw [hY.ends 0 (by omega)] at a; rw [hX.ends 2 (by omega)] at b
        exact congr (congrArg _ a) b
      · have a := cY 1; have b := cX 3; rw [hY.ends 1 (by omega)] at a; rw [hX.ends 3 (by omega)] at b
        exact congr (congrArg _ a) b
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        rw [cY, hY.inner y hy (by simp only [side.name] at h4 h'; repeat' split at h4
                                  all_goals simp_all <;> omega), count_none]
        intro z _ hz
        rcases side.meet hy hz.symm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [side.name] at h'
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        rw [cX, hX.inner y hy (by simp only [side.left] at h4 h'; repeat' split at h4
                                  all_goals simp_all <;> omega), count_none]
        intro z hz hz'
        rcases side.meet hz hz' with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [side.left] at h'

/-- The slopes add up. -/
theorem side_slope {X Y : Diagram} {N N' : Rat} (hX : Slope X N) (hY : Slope Y N') : Slope (side X Y) (N + N') := by
  obtain ⟨a, u, ⟨a1, a2, a3⟩, hu, ⟨u0, u1, u2, u3⟩, harm, huu, hlev⟩ := hX
  obtain ⟨b, v, ⟨b1, b2, b3⟩, hv, ⟨v0, v1, v2, v3⟩, harm', hvv, hlev'⟩ := hY
  obtain ⟨h7, htop⟩ := side.top_spec Y
  have hlY : (mapLabels side.name Y).length = Y.length := by simp [mapLabels]
  have hlX : (mapLabels (side.left Y) X).length = X.length := by simp [mapLabels]
  have pa : paint (side X Y) (b ++ a) = (paint Y b).map (·.map side.name) ++ (paint X a).map (·.map (side.left Y)) := by
    rw [side_eq, paint_append _ _ _ _ (by rw [hlY, b1]), paint_map, paint_map]
  have sp : ∀ y, Space (paint (side X Y) (b ++ a)) y ↔
      Space (paint Y b) (fun n => y (side.name n)) ∧ Space (paint X a) fun n => y (side.left Y n) := fun y => by
    rw [pa, space_append, space_map, space_map]
  have go : ∀ x y, goeritz (paint (side X Y) (b ++ a)) x y =
      goeritz (paint Y b) (fun n => x (side.name n)) (fun n => y (side.name n)) +
      goeritz (paint X a) (fun n => x (side.left Y n)) (fun n => y (side.left Y n)) := fun x y => by
    rw [pa, goeritz_append, goeritz_map, goeritz_map]
  let z : Vec := fun n => if n = 0 ∨ n = 2 ∨ n = 4 then 1 else if n < 6 then 0 else
    if n < side.top Y then v (n - 2) else u (n - side.top Y)
  have zY : ∀ n ∈ labels Y, z (side.name n) = v n := fun n hn => by
    have := htop n hn
    match n with
    | 0 => exact v0.symm
    | 1 => exact v1.symm
    | 2 => exact v2.symm
    | 3 => exact v3.symm
    | n + 4 =>
      have e : side.name (n + 4) = n + 6 := by
        simp only [side.name]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [e]; simp only [z]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; rfl
  have zX : (fun n => z (side.left Y n)) = u := by
    funext n
    match n with
    | 0 => exact u0.symm
    | 1 => exact u1.symm
    | 2 => exact u2.symm
    | 3 => exact u3.symm
    | n + 4 =>
      have e : side.left Y (n + 4) = side.top Y + (n + 4) := by
        simp only [side.left]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      show z (side.left Y (n + 4)) = _
      rw [e]; simp only [z]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 1; omega
  have same : ∀ y : Vec, goeritz (paint Y b) (fun n => z (side.name n)) y = goeritz (paint Y b) v y := fun y =>
    (agree_goeritz zY (fun _ _ => rfl) b1).1
  have sz : Space (paint (side X Y) (b ++ a)) z := by
    rw [sp, zX]; exact ⟨(agree_goeritz (y := v) (y' := v) zY (fun _ _ => rfl) b1).2.mpr hv, hu⟩
  have lev : ∀ y, Space (paint (side X Y) (b ++ a)) y → (y 0 = y 4 ∧ y 1 = y 5) ∧ (y 4 = y 2 ∧ y 5 = y 3) := fun y hy =>
    ⟨hlev _ ((sp y).mp hy).2, hlev' _ ((sp y).mp hy).1⟩
  refine ⟨b ++ a, z, ⟨?_, ?_, ?_⟩, sz, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · rw [side_eq, List.length_append, List.length_append, hlY, hlX, a1, b1]
  · -- both ends of an edge
    have eY : ∀ s < 4 * Y.length, edge (side X Y) s = side.name (edge Y s) := fun s hs => by
      rw [side_eq, edge_left (by rw [hlY]; omega), edge_map _ (by omega)]
    have eX : ∀ s < 4 * X.length, edge (side X Y) (4 * Y.length + s) = side.left Y (edge X s) := fun s hs => by
      rw [side_eq, ← hlY, edge_right, edge_map _ (by omega)]
    have cY : ∀ s < 4 * Y.length, endAt (b ++ a) s = endAt b s := fun s hs => endAt_left (by omega)
    have cX : ∀ s, endAt (b ++ a) (4 * Y.length + s) = endAt a s := fun s => by rw [← b1]; exact endAt_right b a s
    have cross : ∀ s < 4 * Y.length, ∀ t < 4 * X.length, side.name (edge Y s) = side.left Y (edge X t) →
        (endAt a t).1 = !(endAt b s).1 := by
      intro s hs t ht he
      rcases side.meet (edge_mem (by omega)) he with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
        rw [a3 t ht (by omega), b3 s hs (by omega), h, h'] <;> rfl
    have hlen : (side X Y).length = Y.length + X.length := by rw [side_eq, List.length_append, hlY, hlX]
    intro s hs t ht hne he
    rw [hlen] at hs ht
    by_cases h1 : s < 4 * Y.length <;> by_cases h2 : t < 4 * Y.length
    · rw [eY s h1, eY t h2] at he
      rw [cY s h1, cY t h2]; exact b2 s h1 t h2 hne (side.name_inj _ _ he)
    · obtain ⟨t, rfl⟩ : ∃ u, t = 4 * Y.length + u := ⟨t - 4 * Y.length, by omega⟩
      rw [eY s h1, eX t (by omega)] at he
      rw [cY s h1, cX]; exact cross s h1 t (by omega) he
    · obtain ⟨s, rfl⟩ : ∃ u, s = 4 * Y.length + u := ⟨s - 4 * Y.length, by omega⟩
      rw [eY t h2, eX s (by omega)] at he
      rw [cY t h2, cX, cross t h2 s (by omega) he.symm, Bool.not_not]
    · obtain ⟨s, rfl⟩ : ∃ u, s = 4 * Y.length + u := ⟨s - 4 * Y.length, by omega⟩
      obtain ⟨t, rfl⟩ : ∃ u, t = 4 * Y.length + u := ⟨t - 4 * Y.length, by omega⟩
      rw [eX s (by omega), eX t (by omega)] at he
      rw [cX, cX]; exact a2 s (by omega) t (by omega) (by omega) (side.left_inj Y _ _ he)
  · intro s hs he
    rw [side_eq, List.length_append, hlY, hlX] at hs
    by_cases h1 : s < 4 * Y.length
    · rw [side_eq, edge_left (by rw [hlY]; omega), edge_map _ (by omega)] at he ⊢
      rw [endAt_left (by omega)]
      have : edge Y s = 2 ∨ edge Y s = 3 := by simp only [side.name] at he; repeat' split at he
                                               all_goals omega
      rcases this with h | h <;> rw [b3 s h1 (by omega), h] <;> rfl
    · obtain ⟨s, rfl⟩ : ∃ u, s = 4 * Y.length + u := ⟨s - 4 * Y.length, by omega⟩
      have e : edge (mapLabels side.name Y ++ mapLabels (side.left Y) X) (4 * Y.length + s) = side.left Y (edge X s) := by
        rw [← hlY, edge_right, edge_map _ (by omega)]
      rw [side_eq, e] at he ⊢
      rw [← b1, endAt_right]
      have : edge X s = 0 ∨ edge X s = 1 := by simp only [side.left] at he; repeat' split at he
                                               all_goals omega
      rcases this with h | h <;> rw [a3 s (by omega) (by omega), h] <;> rfl
  · intro y hy h01
    obtain ⟨⟨l1, l2⟩, l3, l4⟩ := lev y hy
    obtain ⟨sY, sX⟩ := (sp y).mp hy
    rw [go, same, zX, harm _ sX h01, harm' _ sY (show y 4 = y 5 by rw [← l1, ← l2, h01])]; exact Rat.add_zero 0
  · rw [go, same, zX, huu]
    have : goeritz (paint Y b) v (fun n => z (side.name n)) = goeritz (paint Y b) v v :=
      (agree_goeritz (fun _ _ => rfl) zY b1).1
    rw [this, hvv]; grind
  · intro y hy
    obtain ⟨⟨l1, l2⟩, l3, l4⟩ := lev y hy
    exact ⟨l1.trans l3, l2.trans l4⟩

/-! ## Knots stay knots -/

/-- What a template has to satisfy to take the tangle `Y` beside its gap. -/
def Temp.takes (T : Temp) (M : Nat) (Y : Diagram) : Bool :=
  T.ways.ok around T M && (T.beside M Y).ways.seals around (T.beside M Y) (M + side.top Y)

theorem side_knot {T : Temp} {M : Nat} {X Y : Diagram} (h : T.takes M Y = true) (hX : IsTangle X) (hK : IsKnot (T.plug M X)) :
    IsKnot (T.plug M (side X Y)) := by
  simp only [Temp.takes, Bool.and_eq_true] at h
  obtain ⟨c, o₁, o₂, zb, f⟩ := split around_fine h.1 hX hK
  rw [plug_side]; exact glue_knot around_fine h.2 f

/-- The tangle `Y` with another tangle in place of its left end, and its right ends joined. -/
def ending (Y : Diagram) : Temp := Temp.beside ⟨[], 0, 0, 2, 2⟩ 3 Y

/-- `steps` undo `Y` beside a tangle and leave the edges `0` and `y`. -/
def endingOk (Y : Diagram) (steps : List Short) (y : Nat) : Bool :=
  (ending Y).ways.seals shut (ending Y) (3 + side.top Y) && y < 3 + side.top Y && y != 0 &&
    leadsAll shut (3 + side.top Y) ⟨[], 0, 0, y, y⟩ 0 (ending Y) (ending Y).ways steps 0

theorem side_tie {X Y : Diagram} {steps : List Short} {y : Nat} (h : endingOk Y steps y = true) (hX : IsTangle X)
    (hD : IsKnot (tie X)) : IsKnot (tie (side X Y)) ∧ ∀ {k : Nat}, Unknots (tie X) k → Unknots (tie (side X Y)) k := by
  simp only [endingOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h7 := (side.top_spec Y).1
  obtain ⟨c, o₁, o₂, zb, f⟩ := tie_fits hX hD
  rw [tie, plug_side]
  refine ⟨glue_knot shut_fine h1 f, fun {k} hk => ?_⟩
  have := leadsAll_sound shut_fine f (e := k) (k := 0) (F := ⟨[], 0, 0, y, y⟩) (M := 3 + side.top Y)
    (by rw [Nat.zero_add]; exact .equivalent (tie_as (by omega) h2 (Ne.symm h3) (by omega) X) hk) h1 h4
  rwa [Nat.zero_add] at this

end KnotCert
