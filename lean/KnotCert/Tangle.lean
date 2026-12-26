import KnotCert.Cycles
import KnotCert.Open

/-!
# Diagrams with any tangle in the gap

`T.plug M X` puts the tangle `X` in the gap of the template `T`. If the result is a planar knot
diagram for one template, it is one for every template that passes `sealed`, a finite check that
does not look at `X`.
-/

namespace KnotCert

/-- `X` is a tangle diagram: the loose ends are 0 (lower left), 1 (upper left), 2 (lower right) and
3 (upper right), and every other edge has both its ends in `X`. -/
structure IsTangle (X : Diagram) : Prop where
  ends : ∀ e < 4, (labels X).count e = 1
  inner : ∀ x ∈ labels X, 4 ≤ x → (labels X).count x = 2

def Temp.end' (T : Temp) : Nat → Nat
  | 0 => T.l
  | 1 => T.h
  | 2 => T.r
  | _ => T.t

/-- Names for the edges of the tangle: its ends as in the template, and new names from `M` on. -/
def Temp.name (T : Temp) (M x : Nat) : Nat := if x < 4 then T.end' x else M + x

def Temp.plug (T : Temp) (M : Nat) (X : Diagram) : Diagram := T.rest ++ mapLabels (T.name M) X

/-- Leave the crossing at `s` by the place `k` further round, and follow the edge to `t`. -/
def Leads (k : Nat) (d : Diagram) (s t : Nat) : Prop :=
  s < 4 * d.length ∧ t < 4 * d.length ∧ edge d (round s k) = edge d t ∧ round s k ≠ t

/-- `d` is a planar diagram of a knot: `Good`, and one closed walk goes once along every strand. -/
def IsKnot (d : Diagram) : Prop :=
  ∃ bits, Good d bits ∧ ∃ W, Cyc (Leads 2 d) W ∧ (W ++ W.map (round · 2)).Perm (List.range (4 * d.length))

/-! ## Places -/

theorem round_add (n s k : Nat) : round (4 * n + s) k = 4 * n + round s k := by simp only [round]; omega
theorem round_lt {n s k : Nat} (h : s < 4 * n) : round s k < 4 * n := by simp only [round]; omega
theorem round_round (s j k : Nat) : round (round s j) k = round s (j + k) := by simp only [round]; omega
theorem round_four (s : Nat) : round s 4 = s := by simp only [round]; omega
theorem round_inj {s t k : Nat} (h : round s k = round t k) : s = t := by simp only [round] at h; omega

theorem edge_right (R Z : Diagram) (s : Nat) : edge (R ++ Z) (4 * R.length + s) = edge Z s :=
  Insert.edge_same (by omega) (by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    congr 2; omega)

theorem endAt_left {A B : Bits} {s : Nat} (h : s < 4 * A.length) : endAt (A ++ B) s = endAt A s := by
  simp only [endAt, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]

theorem endAt_right (A B : Bits) (s : Nat) : endAt (A ++ B) (4 * A.length + s) = endAt B s := by
  simp only [endAt, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), show (4 * A.length + s) / 4 - A.length = s / 4 by omega,
    show (4 * A.length + s) % 4 = s % 4 by omega]

def opp (b : Bool × Bool) : Bool × Bool := (!b.1, !b.2)
theorem opp_opp (b : Bool × Bool) : opp (opp b) = b := by simp [opp]

theorem mod_four (s : Nat) : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega

theorem endAt_two (bits : Bits) (s : Nat) : endAt bits (round s 2) = ((endAt bits s).1, !(endAt bits s).2) := by
  have e1 : (round s 2) % 4 = (s % 4 + 2) % 4 := by simp only [round]; omega
  simp only [endAt, round_div, e1]
  rcases mod_four s with h | h | h | h <;> rw [h] <;> simp [endBits]

theorem endAt_one (bits : Bits) (s : Nat) : (endAt bits (round s 1)).1 = !(endAt bits s).1 := by
  have e1 : (round s 1) % 4 = (s % 4 + 1) % 4 := by simp only [round]; omega
  simp only [endAt, round_div, e1]
  rcases mod_four s with h | h | h | h <;> rw [h] <;> simp [endBits]

/-- Swap the colours, or turn the direction round. -/
def flipBits (c o : Bool) (bits : Bits) : Bits := bits.map fun b => (b.1 != c, b.2.1 != o, b.2.2 != o)

theorem endAt_flip {c o : Bool} {bits : Bits} {s : Nat} (h : s < 4 * bits.length) :
    endAt (flipBits c o bits) s = ((endAt bits s).1 != c, (endAt bits s).2 != o) := by
  have h' : s / 4 < bits.length := by omega
  simp only [endAt, flipBits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h', Option.map_some,
    Option.getD_some]
  obtain ⟨a, b, e⟩ := bits[s / 4]
  rcases mod_four s with h | h | h | h <;> rw [h] <;> cases a <;> cases b <;> cases e <;> cases c <;> cases o <;> rfl

theorem range_places (d : Diagram) : (List.range (4 * d.length)).map (edge d) = labels d := by
  have := ends_range (d := d) (bits := List.replicate d.length (true, true, true)) (by simp)
  have h2 := congrArg (List.map (·.1)) this
  rw [List.map_map] at h2
  refine Eq.trans h2.symm ?_
  clear this h2
  induction d with
  | nil => rfl
  | cons c d ih =>
    obtain ⟨a, b, c, e⟩ := c
    simp only [List.length_cons, List.replicate_succ, paint, allEnds, List.flatMap_cons, List.map_append, labels_cons] at ih ⊢
    rw [ih]; rfl

/-! ## The two ends of an edge -/

theorem two_of_length {P : List Nat} (h : P.length = 2) : ∃ a b, P = [a, b] := by
  match P, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem filter_both {x : Nat} : ∀ {E : List End}, (E.map (·.1)).Nodup → (∃ h ∈ E, h.1 = x) →
    ∃ h : End, (both E).filter (·.1 == x) = [h, opposite h]
  | [], _, h => by simp at h
  | a :: E, hn, hx => by
    rw [List.map_cons] at hn
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    have e : both (a :: E) = a :: opposite a :: both E := rfl
    by_cases ha : a.1 = x
    · refine ⟨a, ?_⟩
      have : (both E).filter (·.1 == x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy hyx
        simp only [both, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hy
        obtain ⟨z, hz, h⟩ := hy
        have : z.1 = x := by simp only [beq_iff_eq] at hyx; rcases h with rfl | rfl <;> exact hyx
        exact h1 (by rw [ha, ← this]; exact List.mem_map_of_mem hz)
      have ho : (opposite a).1 = x := ha
      rw [e, List.filter_cons_of_pos (by simpa using ha), List.filter_cons_of_pos (by simpa using ho), this]
    · obtain ⟨h, hh, hhx⟩ := hx
      have hE : ∃ h ∈ E, h.1 = x := by
        rcases List.mem_cons.mp hh with rfl | hh
        · exact absurd hhx ha
        · exact ⟨h, hh, hhx⟩
      obtain ⟨k, hk⟩ := filter_both h2 hE
      have ho : ¬(opposite a).1 = x := ha
      exact ⟨k, by rw [e, List.filter_cons_of_neg (by simpa using ha), List.filter_cons_of_neg (by simpa using ho), hk]⟩

/-- In a planar knot diagram, an edge has two ends and its colour and direction agree there. -/
theorem Good.mates {d : Diagram} {bits : Bits} (h : Good d bits) {s t : Nat} (hs : s < 4 * d.length)
    (ht : t < 4 * d.length) (hst : s ≠ t) (he : edge d s = edge d t) :
    endAt bits t = opp (endAt bits s) ∧ ∀ u < 4 * d.length, edge d u = edge d s → u = s ∨ u = t := by
  obtain ⟨E, W, hp, hn, _, _, _⟩ := h.walks
  rw [ends_range h.len] at hp
  let f : Nat → End := fun s => (edge d s, endAt bits s)
  let P := (List.range (4 * d.length)).filter (edge d · == edge d s)
  have hx : ∃ h ∈ E, h.1 = edge d s := by
    have : f s ∈ both E := hp.mem_iff.mp (List.mem_map_of_mem (List.mem_range.mpr hs))
    simp only [both, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at this
    obtain ⟨z, hz, h⟩ := this
    exact ⟨z, hz, by rcases h with h | h <;> rw [show edge d s = (f s).1 from rfl, h]; rfl⟩
  obtain ⟨k, hk⟩ := filter_both hn hx
  have p1 : (P.map f).Perm [k, opposite k] := by
    have := hp.filter (·.1 == edge d s)
    rw [hk, List.filter_map] at this
    exact this
  have hN : P.Nodup := List.nodup_range.filter _
  have ms : s ∈ P := by simp [P, hs]
  have mt : t ∈ P := by simp [P, ht, he]
  have hl : P.length = 2 := by have := p1.length_eq; simpa using this
  have hsub : ∀ u ∈ P, u = s ∨ u = t := by
    obtain ⟨a, b, hab⟩ := two_of_length hl
    intro u hu
    rw [hab] at ms mt hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ms mt hu
    omega
  refine ⟨?_, fun u hu hus => hsub u (by simp [P, hu, hus])⟩
  have p2 : [s, t].Perm P := (List.perm_ext_iff_of_nodup (by simp [hst]) hN).mpr fun u => by
    constructor
    · intro h; simp at h; rcases h with rfl | rfl <;> assumption
    · intro h; have := hsub u h; simpa using this
  have p3 := (p2.map f).trans p1
  have : f t = opposite (f s) := by
    simp only [List.map_cons, List.map_nil] at p3
    have m1 : f s = k ∨ f s = opposite k := by simpa using p3.mem_iff.mp (List.mem_cons_self ..)
    rcases m1 with h | h
    · have := (h ▸ p3).cons_inv
      rw [h]; simpa using this
    · have := (p3.trans (.swap _ _ _))
      rw [h] at this ⊢
      have := this.cons_inv
      rw [opposite_opposite]; simpa using this
  have := congrArg (·.2) this
  exact this

theorem Good.det {d : Diagram} {bits : Bits} (h : Good d bits) (k : Nat) : Det (Leads k d) := by
  intro s t t' ⟨h1, h2, h3, h4⟩ ⟨_, h2', h3', h4'⟩
  rcases (h.mates (round_lt h1) h2 h4 h3).2 t' h2' h3'.symm with h | h
  · exact absurd h.symm h4'
  · exact h.symm

theorem count_places (X : Diagram) (x : Nat) :
    ((List.range (4 * X.length)).filter (edge X · == x)).length = (labels X).count x := by
  rw [← range_places X, List.count, List.countP_map, List.countP_eq_length_filter]; rfl

theorem IsTangle.place {X : Diagram} (h : IsTangle X) {e : Nat} (he : e < 4) : ∃ s < 4 * X.length, edge X s = e := by
  have := h.ends e he
  rw [← count_places] at this
  obtain ⟨s, hs⟩ := List.exists_mem_of_length_pos (l := (List.range (4 * X.length)).filter (edge X · == e)) (by omega)
  simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hs
  exact ⟨s, hs⟩

theorem IsTangle.one {X : Diagram} (h : IsTangle X) {s t : Nat} (hs : s < 4 * X.length) (ht : t < 4 * X.length)
    (h1 : edge X s < 4) (h2 : edge X s = edge X t) : s = t := by
  have := h.ends _ h1
  rw [← count_places] at this
  have ms : s ∈ (List.range (4 * X.length)).filter (edge X · == edge X s) := by simp [hs]
  have mt : t ∈ (List.range (4 * X.length)).filter (edge X · == edge X s) := by simp [ht, h2]
  match hP : (List.range (4 * X.length)).filter (edge X · == edge X s), this with
  | [a], _ => rw [hP] at ms mt; simp at ms mt; omega

theorem IsTangle.mate {X : Diagram} (h : IsTangle X) {s : Nat} (hs : s < 4 * X.length) (h1 : 4 ≤ edge X s) :
    ∃ t < 4 * X.length, s ≠ t ∧ edge X t = edge X s := by
  have := h.inner _ (edge_mem (by omega)) h1
  rw [← count_places] at this
  obtain ⟨a, b, hab⟩ := two_of_length this
  have hN : [a, b].Nodup := hab ▸ List.nodup_range.filter _
  have key : ∀ t ∈ [a, b], t < 4 * X.length ∧ edge X t = edge X s := fun t ht => by
    rw [← hab] at ht; simpa using ht
  have hne : a ≠ b := by simpa using hN
  by_cases ha : s = a
  · exact ⟨b, (key b (by simp)).1, ha ▸ hne, (key b (by simp)).2⟩
  · exact ⟨a, (key a (by simp)).1, ha, (key a (by simp)).2⟩

end KnotCert
