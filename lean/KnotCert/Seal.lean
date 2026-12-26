import KnotCert.Tangle
import KnotCert.Quick

/-!
# The finite check of a template

What a template does to the strands and faces that come out of the gap, and why that is all that
matters for a tangle.
-/

namespace KnotCert

/-- How the outside of the gap joins up: face `e` of the gap, which starts after the end `e`, comes
back at the end `face e`. The faces of the whole diagram that meet the tangle number `faces` more than
the crossings of the tangle. `tones` are the colours that can occur beside the end 3. -/
structure Kind where
  face : List Nat
  faces : Nat
  tones : List Bool

/-- All four ends go on into one piece of diagram. -/
def around : Kind := ⟨[1, 3, 0, 2], 3, [true]⟩

/-- The ends 0 and 1 are joined, and so are 2 and 3. -/
def shut : Kind := ⟨[1, 0, 3, 2], 2, [true, false]⟩

/-- Every strand that leaves through 0 comes back through 1, and through 2 back through 3. -/
def across : List Nat := [1, 0, 3, 2]

/-- The ways through the crossings of a template from each end, along strands and round faces, and the faces
that never meet the gap. -/
structure Ways where
  strands : List (List Nat)
  sides : List (List Nat)
  closed : List (List Nat)

/-- From the edge `x`, through the places of the list, to the edge `y`. -/
def passes (k : Nat) (R : Diagram) : Nat → Option Nat → List Nat → Nat → Bool
  | x, _, [], y => x == y
  | x, last, p :: D, y => p < 4 * R.length && edge R p == x && last != some p &&
      passes k R (edge R (round p k)) (some (round p k)) D y

/-- The same as `passes`, with the edges looked up in one large number. -/
def passesQ (k N m : Nat) : Nat → Option Nat → List Nat → Nat → Bool
  | x, _, [], y => x == y
  | x, last, p :: D, y => p < m && look N p == x && last != some p &&
      passesQ k N m (look N (round p k)) (some (round p k)) D y

theorem passes_of_quick {k : Nat} {R : Diagram} (h : ∀ x ∈ labels R, x < 256) : ∀ {D : List Nat} {x y : Nat} {last : Option Nat},
    passesQ k (code R) (4 * R.length) x last D y = true → passes k R x last D y = true
  | [], _, _, _, hp => hp
  | p :: D, x, y, last, hp => by
    simp only [passesQ, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [passes, Bool.and_eq_true, decide_eq_true_eq]
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
    have hr : round p k < 4 * R.length := by simp only [round]; omega
    rw [look_code h h1] at h2
    rw [look_code h hr] at h4
    exact ⟨⟨⟨h1, h2⟩, h3⟩, passes_of_quick h h4⟩

def Ways.ok (K : Kind) (T : Temp) (M : Nat) (W : Ways) : Bool :=
  let N := code T.rest
  let m := 4 * T.rest.length
  M ≤ 256 && T.below M && (List.range 4).all (fun e =>
    passesQ 2 N m (T.end' e) none (W.strands.getD e []) (T.end' (across.getD e 0)) &&
    passesQ 1 N m (T.end' e) none (W.sides.getD e []) (T.end' (K.face.getD e 0))) &&
  tick ((List.range 4).flatMap (W.sides.getD · []) ++ W.closed.flatten) 0 == some (2 ^ m - 1) &&
  W.closed.all (fun f => turnsRound N (f.headD 0) f) && W.closed.length + K.faces == T.rest.length + 2

/-- A step inside the tangle, or out through one end and back through `next`. -/
def Hops (k : Nat) (next : List Nat) (X : Diagram) (a b : Nat) : Prop :=
  a < 4 * X.length ∧ b < 4 * X.length ∧ round a k ≠ b ∧
    edge X b = if edge X (round a k) < 4 then next.getD (edge X (round a k)) 0 else edge X (round a k)

/-- The way through the template after the place `a` of the tangle. -/
def out (k : Nat) (D : List (List Nat)) (X : Diagram) (a : Nat) : List Nat :=
  if edge X (round a k) < 4 then D.getD (edge X (round a k)) [] else []

theorem plug_length (T : Temp) (M : Nat) (X : Diagram) : (T.plug M X).length = T.rest.length + X.length := by
  simp [Temp.plug, mapLabels]

theorem plug_left {T : Temp} {M : Nat} {X : Diagram} {s : Nat} (h : s < 4 * T.rest.length) :
    edge (T.plug M X) s = edge T.rest s := edge_left (by omega)

theorem plug_right {T : Temp} {M : Nat} {X : Diagram} {s : Nat} (h : s < 4 * X.length) :
    edge (T.plug M X) (4 * T.rest.length + s) = T.name M (edge X s) := by
  rw [Temp.plug, edge_right, edge_map _ (by omega)]

theorem passes_lt {k : Nat} {R : Diagram} : ∀ {D : List Nat} {x y : Nat} {last : Option Nat}, passes k R x last D y = true →
    ∀ p ∈ D, p < 4 * R.length
  | [], _, _, _, _, p, hp => by simp at hp
  | q :: D, x, y, last, h, p, hp => by
    simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1.1.1
    · exact passes_lt h.2 p hp

theorem passes_walk {k : Nat} {T : Temp} {M : Nat} {X : Diagram} {b : Nat} (hb : b < 4 * X.length) {y : Nat}
    (hy : edge (T.plug M X) (4 * T.rest.length + b) = y) : ∀ {D : List Nat} {s x : Nat} {last : Option Nat},
    passes k T.rest x last D y = true → s < 4 * (T.plug M X).length → edge (T.plug M X) (round s k) = x →
    (∀ p < 4 * T.rest.length, round s k = p → last = some p) → (D = [] → round s k ≠ 4 * T.rest.length + b) →
    Walk (Leads k (T.plug M X)) s D (4 * T.rest.length + b)
  | [], s, x, last, h, hs, hx, _, hne => by
    simp only [passes, beq_iff_eq] at h
    exact ⟨hs, by rw [plug_length]; omega, by rw [hx, hy, h], hne rfl⟩
  | p :: D, s, x, last, h, hs, hx, hl, _ => by
    simp only [passes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hp : p < 4 * (T.plug M X).length := by rw [plug_length]; omega
    refine ⟨⟨hs, hp, by rw [hx, plug_left h1, h2], fun he => h3 (hl p h1 he)⟩, ?_⟩
    refine passes_walk hb hy h4 hp (plug_left (round_lt h1)) (fun q _ he => by rw [he]) (fun _ => ?_)
    have := round_lt (k := k) h1; omega

theorem getD_lt4 : ∀ e < 4, across.getD e 0 < 4 ∧ across.getD e 0 ≠ e := by decide

/-- One hop is one walk through the whole diagram. -/
theorem hop_walk {k : Nat} {T : Temp} {M : Nat} {X : Diagram} {next : List Nat} {D : List (List Nat)}
    (hn : ∀ e < 4, next.getD e 0 < 4)
    (hD : ∀ e < 4, passes k T.rest (T.end' e) none (D.getD e []) (T.end' (next.getD e 0)) = true) {a b : Nat}
    (h : Hops k next X a b) :
    Walk (Leads k (T.plug M X)) (4 * T.rest.length + a) (out k D X a) (4 * T.rest.length + b) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ha : 4 * T.rest.length + a < 4 * (T.plug M X).length := by rw [plug_length]; omega
  have hb : 4 * T.rest.length + b < 4 * (T.plug M X).length := by rw [plug_length]; omega
  have hne : round (4 * T.rest.length + a) k ≠ 4 * T.rest.length + b := by rw [round_add]; omega
  have hr : edge (T.plug M X) (round (4 * T.rest.length + a) k) = T.name M (edge X (round a k)) := by
    rw [round_add, plug_right (round_lt h1)]
  simp only [out]
  split
  · next he =>
    rw [if_pos he] at h4
    refine passes_walk h2 (y := T.end' (next.getD (edge X (round a k)) 0)) ?_ (hD _ he) ha ?_ ?_ (fun _ => hne)
    · rw [plug_right h2, h4, Temp.name, if_pos (hn _ he)]
    · rw [hr, Temp.name, if_pos he]
    · intro p hp hq; rw [round_add] at hq; omega
  · next he =>
    rw [if_neg he] at h4
    exact ⟨ha, hb, by rw [hr, plug_right h2, h4], hne⟩

theorem hop_next {k : Nat} {X : Diagram} (hX : IsTangle X) {next : List Nat}
    (hn : ∀ e < 4, next.getD e 0 < 4 ∧ next.getD e 0 ≠ e) {a : Nat} (ha : a < 4 * X.length) :
    ∃ b, b < 4 * X.length ∧ Hops k next X a b := by
  by_cases he : edge X (round a k) < 4
  · obtain ⟨b, hb, hbe⟩ := hX.place (hn _ he).1
    refine ⟨b, hb, ha, hb, fun h => (hn _ he).2 (by rw [← hbe, h]), by rw [if_pos he, hbe]⟩
  · obtain ⟨b, hb, h1, h2⟩ := hX.mate (round_lt (k := k) ha) (by omega)
    exact ⟨b, hb, ha, hb, h1, by rw [if_neg he, h2]⟩

theorem hop_detours {k : Nat} {T : Temp} {M : Nat} {X : Diagram} {bits : Bits}
    (G : Good (T.plug M X) bits) (hX : IsTangle X) {next : List Nat} {D : List (List Nat)}
    (hn : ∀ e < 4, next.getD e 0 < 4 ∧ next.getD e 0 ≠ e)
    (hD : ∀ e < 4, passes k T.rest (T.end' e) none (D.getD e []) (T.end' (next.getD e 0)) = true) :
    Detours (Leads k (T.plug M X)) (Hops k next X) (· < 4 * X.length) (4 * T.rest.length ≤ ·)
      (4 * T.rest.length + ·) (out k D X) where
  step := G.det k
  walk _ _ h := hop_walk (fun e he => (hn e he).1) hD h
  inj a b h := by simpa using h
  stay a := by simp
  out a x hx := by
    simp only [out] at hx
    split at hx
    · next he => have := passes_lt (hD _ he) x hx; omega
    · simp at hx
  next a ha := hop_next hX hn ha

theorem goes_cyc {d : Diagram} {f : List Nat} (hf : ∀ s ∈ f, s < 4 * d.length) :
    goesRound d (f.headD 0) f = true ↔ Cyc (Leads 1 d) f := by
  have key : ∀ {W : List Nat} {x s : Nat}, x < 4 * d.length → (∀ y ∈ s :: W, y < 4 * d.length) →
      (goesRound d x (s :: W) = true ↔ Walk (Leads 1 d) s W x) := by
    intro W
    induction W with
    | nil =>
      intro x s hx hW
      have := hW s (by simp)
      simp [goesRound, Walk, Leads, hx, this]
    | cons t W ih =>
      intro x s hx hW
      have h1 := hW s (by simp); have h2 := hW t (by simp)
      simp only [goesRound, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Walk,
        ih hx fun y hy => hW y (List.mem_cons_of_mem _ hy)]
      simp [Leads, h1, h2]
  cases f with
  | nil => simp [goesRound, Cyc]
  | cons x f => exact key (hf x (by simp)) hf

end KnotCert
