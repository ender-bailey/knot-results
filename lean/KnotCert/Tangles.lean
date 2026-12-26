import KnotCert.TangleP
import KnotCert.TangleQ
import KnotCert.Conway
import KnotCert.Single

/-!
# Any tangle in the free spot of the two families

The knots `P n` and `Q n` have a row of crossings, and here any tangle `X` takes its place. `P_tangle` and
`Q_tangle`: if the closed tangle `tie X` can be undone in `k` changes, then the sum with 5_1 can be undone in `3 + k`.
Nothing is assumed. `X` is a tangle diagram (`IsTangle`), and the two diagrams it is used in must be planar diagrams
of knots (`IsKnot`), not of links.

So 5_1 fails to add with every such knot for which `tie X` is the round unknot and that needs two changes:
`P_tangle_fails` and `Q_tangle_fails`.
-/

namespace KnotCert

/-- Join the ends 0 and 1 of a tangle, and the ends 2 and 3. For a row of crossings, this undoes the row. -/
def tie (X : Diagram) : Diagram := Temp.plug ⟨[], 0, 0, 2, 2⟩ 3 X

/-- `P n` and `Q n` with a tangle in place of the row. -/
def PT (X : Diagram) : Diagram := (gap [-1, -1, -1, -4, -1, -2]).plug 23 X
def QT (X : Diagram) : Diagram := (gap [2, 1, 2, 1, 2, 1, 2]).plug 25 X

/-- The names of the edges in the tangle can start anywhere. -/
theorem plug_from {T : Temp} {M M' : Nat} (h : T.below M = true) (hM : M ≤ M') (X : Diagram) :
    Equivalent (T.plug M X) (T.plug M' X) := by
  obtain ⟨hR, h1, h2, h3, h4⟩ := Temp.below_iff.mp h
  have hend : ∀ x, T.end' x < M := fun x => by
    match x with
    | 0 => exact h1
    | 1 => exact h2
    | 2 => exact h3
    | _ + 3 => exact h4
  let f : Nat → Nat := fun x => if x < M then x else x + (M' - M)
  have e : mapLabels f (T.plug M X) = T.plug M' X := by
    have : f ∘ T.name M = T.name M' := by
      funext x; simp only [f, Function.comp, Temp.name]
      split
      · rw [if_pos (hend x)]
      · rw [if_neg (by omega)]; omega
    rw [Temp.plug, mapLabels_append, mapLabels_comp, this, mapLabels_id fun x hx => if_pos (hR x hx)]; rfl
  rw [← e]
  refine equiv_map fun x _ y _ hxy => ?_
  simp only [f] at hxy
  split at hxy <;> split at hxy <;> omega

theorem tie_as {x y M : Nat} (hx : x < M) (hy : y < M) (hxy : x ≠ y) (hM : 3 ≤ M) (X : Diagram) :
    Equivalent (Temp.plug ⟨[], x, x, y, y⟩ M X) (tie X) := by
  let f : Nat → Nat := fun z => if z = 0 then x else if z = 2 then y else z + (M - 3)
  have e : mapLabels f (tie X) = Temp.plug ⟨[], x, x, y, y⟩ M X := by
    have : f ∘ Temp.name ⟨[], 0, 0, 2, 2⟩ 3 = Temp.name ⟨[], x, x, y, y⟩ M := by
      funext z; simp only [f, Function.comp, Temp.name]
      split
      · match z with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | _ + 3 => rfl
      · rw [if_neg (by omega), if_neg (by omega)]; omega
    simp only [tie, Temp.plug, List.nil_append]
    rw [mapLabels_comp, this]
  rw [← e]
  refine .symm (equiv_map fun a ha b hb hab => ?_)
  have big : ∀ z ∈ labels (tie X), z = 0 ∨ z = 2 ∨ 7 ≤ z := by
    intro z hz
    simp only [tie, Temp.plug, List.nil_append] at hz
    rw [labels_map] at hz
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    simp only [Temp.name]
    split
    · match w with
      | 0 => exact .inl rfl
      | 1 => exact .inl rfl
      | 2 => exact .inr (.inl rfl)
      | _ + 3 => exact .inr (.inl rfl)
    · omega
  have ha := big a ha; have hb := big b hb
  simp only [f] at hab
  split at hab <;> split at hab <;> (try split at hab) <;> (try split at hab) <;> omega

theorem Temp.sum_plug (d : Diagram) (T : Temp) (M : Nat) (X : Diagram) (h : 1 ∈ labels T.rest) :
    connectedSum d (T.plug M X) = (T.sum d).plug (M + (labels d).foldl max 0) X := by
  have h1 : 1 + (labels d).foldl max 0 ∈ labels (mapLabels (· + (labels d).foldl max 0) T.rest) := by
    rw [labels_map]; exact List.mem_map_of_mem h
  have e : (· + (labels d).foldl max 0) ∘ T.name M = (T.sum d).name (M + (labels d).foldl max 0) := by
    funext x; simp only [Function.comp, Temp.name]
    split
    · match x with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | _ + 3 => rfl
    · omega
  show replaceFirst 1 _ d ++ replaceFirst _ 1 (mapLabels (· + (labels d).foldl max 0) (T.plug M X)) = _
  rw [Temp.plug, mapLabels_append, replaceFirst_left _ h1, mapLabels_comp, e]
  simp only [Temp.sum, Temp.plug, List.append_assoc]

theorem tie_fits {X : Diagram} (hX : IsTangle X) (h : IsKnot (tie X)) : ∃ c o₁ o₂ zb, Fitting shut X c o₁ o₂ zb :=
  split shut_fine (W := Temp.ways ⟨[], 0, 0, 2, 2⟩) (by decide +kernel) hX h

/-- For every tangle `X`: if `k` changes undo `tie X`, then `3 + k` undo the sum of 5_1 with `PT X`. -/
theorem P_tangle {X : Diagram} (hX : IsTangle X) (hP : IsKnot (PT X)) (hD : IsKnot (tie X)) {k : Nat}
    (h : Unknots (tie X) k) : Unknots (connectedSum Lower.k5_1 (PT X)) (3 + k) := by
  obtain ⟨c, o₁, o₂, zb, f⟩ := split around_fine (W := (gap [-1, -1, -1, -4, -1, -2]).ways) (by decide +kernel) hX hP
  obtain ⟨c', o₁', o₂', zb', f'⟩ := tie_fits hX hD
  rw [PT, Temp.sum_plug _ _ _ _ (by decide), show (gap _).sum Lower.k5_1 = TangleP.bare by decide +kernel]
  refine .equivalent (plug_from (by decide +kernel) (by decide : _ ≤ 60) X) (TangleP.to_kink f f' ?_)
  refine .equivalent (plug_step shut_fine (T' := TangleP.kink.after (.r1 0 0)) (W := TangleP.kink.ways) (m := .r1 0 0)
    (W' := (TangleP.kink.after (.r1 0 0)).ways) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl f') ?_
  exact .equivalent (tie_as (by decide) (by decide) (by decide) (by decide) X) h

/-- For every tangle `X`: if `k` changes undo `tie X`, then `3 + k` undo the sum of 5_1 with `QT X`. -/
theorem Q_tangle {X : Diagram} (hX : IsTangle X) (hQ : IsKnot (QT X)) (hD : IsKnot (tie X)) {k : Nat}
    (h : Unknots (tie X) k) : Unknots (connectedSum Lower.k5_1 (QT X)) (3 + k) := by
  obtain ⟨c, o₁, o₂, zb, f⟩ := split around_fine (W := (gap [2, 1, 2, 1, 2, 1, 2]).ways) (by decide +kernel) hX hQ
  obtain ⟨c', o₁', o₂', zb', f'⟩ := tie_fits hX hD
  rw [QT, Temp.sum_plug _ _ _ _ (by decide), show (gap _).sum Lower.k5_1 = TangleQ.bare by decide +kernel]
  refine .equivalent (plug_from (by decide +kernel) (by decide : _ ≤ 60) X) (TangleQ.to_kink f f' ?_)
  refine .equivalent (plug_step shut_fine (T' := TangleQ.kink.after (.r1 0 3)) (W := TangleQ.kink.ways) (m := .r1 0 3)
    (W' := (TangleQ.kink.after (.r1 0 3)).ways) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl f') ?_
  exact .equivalent (tie_as (by decide) (by decide) (by decide) (by decide) X) h

/-- 5_1 fails to add with `PT X` whenever the closed tangle is unknotted and `PT X` needs two changes. -/
theorem P_tangle_fails {X : Diagram} (hX : IsTangle X) (hP : IsKnot (PT X)) (hD : IsKnot (tie X))
    (h : Unknots (tie X) 0) (h2 : ∀ k, Unknots (PT X) k → 2 ≤ k) :
    Fails Lower.k5_1 (PT X) (connectedSum Lower.k5_1 (PT X)) :=
  ⟨3, P_tangle hX hP hD h, fun a b ha hb => by have := Lower.needs_5_1 ha; have := h2 b hb; omega⟩

theorem Q_tangle_fails {X : Diagram} (hX : IsTangle X) (hQ : IsKnot (QT X)) (hD : IsKnot (tie X))
    (h : Unknots (tie X) 0) (h2 : ∀ k, Unknots (QT X) k → 2 ≤ k) :
    Fails Lower.k5_1 (QT X) (connectedSum Lower.k5_1 (QT X)) :=
  ⟨3, Q_tangle hX hQ hD h, fun a b ha hb => by have := Lower.needs_5_1 ha; have := h2 b hb; omega⟩

end KnotCert
