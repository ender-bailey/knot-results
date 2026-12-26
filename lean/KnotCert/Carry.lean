import KnotCert.Glue
import KnotCert.Chain

/-!
# Moves that leave the tangle alone

`leadsAll` checks a list of steps on templates. `leadsAll_sound`: the steps then work with any
tangle in the gap that fits.
-/

namespace KnotCert

/-! ## Finding the ways through a template

Nothing here has to be trusted or proved, because `Ways.seals` tests the result. -/

def partner (es N s : Nat) : Option Nat :=
  let t := look es s
  if t == 0 && (s == 0 || look N 0 != look N s) then none else some t

def wayFrom (es N k : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, p =>
    match partner es N (round p k) with
    | none => [p]
    | some t => p :: wayFrom es N k n t

def Temp.way (T : Temp) (es N k e : Nat) : List Nat :=
  if (List.range 4).any (fun e' => e' != e && T.end' e' == T.end' e) then []
  else match (List.range (4 * T.rest.length)).find? (look N · == T.end' e) with
    | none => []
    | some p => wayFrom es N k (4 * T.rest.length) p

def Temp.ways (T : Temp) : Ways :=
  let N := code T.rest
  let m := 4 * T.rest.length
  let es := joins N (List.range m) 0 0
  let sides := (List.range 4).map (T.way es N 1)
  ⟨(List.range 4).map (T.way es N 2), sides, facesFrom es m (List.range m) (ticks sides.flatten 0)⟩

/-! ## One step -/

theorem Temp.moves_plug {T T' : Temp} {m : Move} (h : T.moves T' m = true) {M : Nat} (hM : T.below M = true)
    (X : Diagram) : applyMove (T.plug M X) m = some (T'.plug M X) := by
  simp only [Temp.moves] at h
  split at h
  · contradiction
  next R' f hm =>
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have e : f ∘ T.name M = T'.name M := by
    funext x
    simp only [Function.comp, Temp.name]
    split
    · match x with
      | 0 => exact h2
      | 1 => exact h3
      | 2 => exact h4
      | _ + 3 => exact h5
    · exact openMove_far hm (Temp.below_iff.mp hM).1 _ (by omega)
  rw [Temp.plug, openMove_spec hm, mapLabels_comp, e, h1]; rfl

/-- The path that `keepsTogether` asks for can be found without the tangle, whatever its colours. -/
def Temp.stays (K : Kind) (T : Temp) (W : Ways) (m : Move) : Bool :=
  match m with
  | .r2 i _ j _ => i < T.rest.length && j < T.rest.length &&
    K.tones.all fun c => [true, false].all fun o₁ => [true, false].all fun o₂ =>
      keepsTogether T.rest ⟨W.tints T.rest.length c o₁ o₂, [], []⟩ (findPath T.rest m) m
  | _ => true

theorem isPath_mono {A B : List (Nat × Nat)} (h : ∀ x ∈ A, x ∈ B) : ∀ {p : List Nat}, isPath A p = true → isPath B p = true
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: p, hp => by
    simp only [isPath, Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hp ⊢
    exact ⟨hp.1.imp (h _) (h _), isPath_mono h hp.2⟩

theorem together_left {R Z : Diagram} {A B : Bits} {path : List Nat} {i r j s : Nat} {w f w' f'} (hi : i < R.length)
    (hj : j < R.length) (hA : A.length = R.length) (h : keepsTogether R ⟨A, w, f⟩ path (.r2 i r j s) = true) :
    keepsTogether (R ++ Z) ⟨A ++ B, w', f'⟩ path (.r2 i r j s) = true := by
  have hP : (paint R A).length = R.length := paint_len hA
  simp only [keepsTogether] at h ⊢
  rw [paint_append _ _ _ _ hA, List.getElem?_append_left (by omega)]
  split at h
  · contradiction
  next C _ =>
  simp only [Bool.and_eq_true] at h ⊢
  by_cases hij : i = j
  · subst hij
    simp only [Nat.max_self, Nat.min_self] at h ⊢
    rw [edge_left (by omega), edge_left (by omega)]
    refine ⟨h.1, isPath_mono (fun x hx => ?_) h.2⟩
    rw [List.eraseIdx_append_of_lt_length (by omega)]
    by_cases hl : i < ((paint R A).eraseIdx i).length
    · rw [List.eraseIdx_append_of_lt_length hl, corners_append]; exact List.mem_append_left _ hx
    · rw [List.eraseIdx_of_length_le (by omega)] at hx
      rw [List.eraseIdx_append_of_length_le (by omega), corners_append]; exact List.mem_append_left _ hx
  · rw [edge_left (by omega), edge_left (by omega)]
    refine ⟨h.1, isPath_mono (fun x hx => ?_) h.2⟩
    rw [List.eraseIdx_append_of_lt_length (by omega), List.eraseIdx_append_of_lt_length (by
      rw [List.length_eraseIdx]; split <;> omega), corners_append]
    exact List.mem_append_left _ hx

theorem Fitting.fits {K : Kind} (hK : K.Fine) {T : Temp} {M : Nat} {W : Ways} {X : Diagram} (hW : W.seals K T M = true)
    {c o₁ o₂ : Bool} {zb : Bits} (hX : Fitting K X c o₁ o₂ zb) :
    ∃ L : Layout, L.bits = W.tints T.rest.length c o₁ o₂ ++ zb ∧ L.fits (T.plug M X) = true :=
  (glue hK hW hX).fits

theorem seals_below {K : Kind} {T : Temp} {M : Nat} {W : Ways} (hW : W.seals K T M = true) : T.below M = true := by
  simp only [Ways.seals, Bool.and_eq_true] at hW
  exact (Ways.ok_spec hW.1).1

theorem tints_length (W : Ways) (n : Nat) (c o₁ o₂ : Bool) : (W.tints n c o₁ o₂).length = n := by simp [Ways.tints]

theorem plug_step {K : Kind} (hK : K.Fine) {T T' : Temp} {M : Nat} {W W' : Ways} {X : Diagram} {m : Move}
    (h : W.seals K T M = true) (h' : W'.seals K T' M = true) (hm : T.moves T' m = true) (hs : T.stays K W m = true)
    {c o₁ o₂ : Bool} {zb : Bits} (hX : Fitting K X c o₁ o₂ zb) : Equivalent (T.plug M X) (T'.plug M X) := by
  obtain ⟨L, l1, l2⟩ := hX.fits hK h
  obtain ⟨L', _, l3⟩ := hX.fits hK h'
  have hmove := Temp.moves_plug hm (seals_below h) X
  cases m with
  | r1 => exact .move _ L L' [] l2 l3 rfl hmove
  | r3 => exact .move _ L L' [] l2 l3 rfl hmove
  | r2 i r j s =>
    simp only [Temp.stays, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
    obtain ⟨⟨hi, hj⟩, hs⟩ := hs
    have := hs c hX.tone_in o₁ (by cases o₁ <;> simp) o₂ (by cases o₂ <;> simp)
    refine .move _ L L' (findPath T.rest (.r2 i r j s)) l2 l3 ?_ hmove
    obtain ⟨b, w, f⟩ := L
    simp only at l1; subst l1
    exact together_left hi hj (tints_length ..) this

theorem change_plug {T : Temp} {M i : Nat} {X : Diagram} (hi : i < T.rest.length) :
    change (T.plug M X) i = Temp.plug { T with rest := change T.rest i } M X := by
  simp only [change, Temp.plug]
  rw [modify_left _ _ _ _ hi]; rfl

/-! ## Many steps -/

def leadsAll (K : Kind) (M : Nat) (F : Temp) (k : Nat) : Temp → Ways → List Short → Nat → Bool
  | T, _, [], n => decide (T = F) && n == k
  | T, W, .move m :: rest, n =>
    let T' := T.after m
    let W' := T'.ways
    W'.seals K T' M && T.moves T' m && T.stays K W m && leadsAll K M F k T' W' rest n
  | T, _, .undo m T' :: rest, n =>
    let W' := T'.ways
    W'.seals K T' M && T'.moves T m && T'.stays K W' m && leadsAll K M F k T' W' rest n
  | _, _, .change _ :: _, 0 => false
  | T, _, .change i :: rest, n + 1 =>
    let T' := { T with rest := KnotCert.change T.rest i }
    let W' := T'.ways
    i < T.rest.length && W'.seals K T' M && leadsAll K M F k T' W' rest n

theorem leadsAll_sound {K : Kind} (hK : K.Fine) {M : Nat} {F : Temp} {k : Nat} {X : Diagram} {c o₁ o₂ : Bool} {zb : Bits}
    (hX : Fitting K X c o₁ o₂ zb) {e : Nat} (hF : Unknots (F.plug M X) (k + e)) : ∀ {s : List Short} {T : Temp} {W : Ways} {n : Nat},
    W.seals K T M = true → leadsAll K M F k T W s n = true → Unknots (T.plug M X) (n + e)
  | [], T, W, n, _, h => by
    simp only [leadsAll, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hF
  | .move m :: rest, T, W, n, hW, h => by
    simp only [leadsAll, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact .equivalent (plug_step hK hW h1 h2 h3 hX) (leadsAll_sound hK hX hF h1 h4)
  | .undo m T' :: rest, T, W, n, hW, h => by
    simp only [leadsAll, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact .equivalent (.symm (plug_step hK h1 hW h2 h3 hX)) (leadsAll_sound hK hX hF h1 h4)
  | .change i :: rest, T, W, 0, _, h => by simp [leadsAll] at h
  | .change i :: rest, T, W, n + 1, _, h => by
    simp only [leadsAll, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [Nat.add_right_comm]
    exact .change i (change_plug h1 ▸ leadsAll_sound hK hX hF h2 h3)

end KnotCert
