import KnotCert.Good

/-!
# A quick check that a diagram is a planar knot diagram

`quick d L` checks the same as `goodCheck`, but looks edges up in one large number and ticks off
places as binary digits. Lean's kernel computes with large numbers fast.
-/

namespace KnotCert

theorem edge_shift (c : Crossing) (d : Diagram) (s : Nat) : edge (c :: d) (s + 4) = edge d s := by
  simp only [edge, show (s + 4) / 4 = s / 4 + 1 by omega, show (s + 4) % 4 = s % 4 by omega]; rfl

/-- The labels, eight binary digits each. -/
def code : Diagram → Nat
  | [] => 0
  | (a, b, c, e) :: d => a + 256 * (b + 256 * (c + 256 * (e + 256 * code d)))

def look (N s : Nat) : Nat := (N >>> (8 * s)) % 256

theorem look_succ {a N s : Nat} (h : a < 256) : look (a + 256 * N) (s + 1) = look N s := by
  simp only [look, Nat.shiftRight_eq_div_pow, Nat.mul_add, Nat.mul_one, Nat.add_comm (8 * s) 8, Nat.pow_add,
    ← Nat.div_div_eq_div_mul]
  rw [show (2 : Nat) ^ 8 = 256 from rfl, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

theorem look_zero {a N : Nat} (h : a < 256) : look (a + 256 * N) 0 = a := by
  simp only [look, Nat.mul_zero, Nat.shiftRight_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem look_code : ∀ {d : Diagram}, (∀ x ∈ labels d, x < 256) → ∀ {s : Nat}, s < 4 * d.length →
    look (code d) s = edge d s
  | [], _, s, hs => by simp at hs
  | (a, b, c, e) :: d, h, s, hs => by
    simp only [labels_cons, List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    rcases s with _ | _ | _ | _ | s
    · exact look_zero h1
    · rw [code, look_succ h1]; exact look_zero h2
    · rw [code, look_succ h1, look_succ h2]; exact look_zero h3
    · rw [code, look_succ h1, look_succ h2, look_succ h3]; exact look_zero h4
    · rw [code, look_succ h1, look_succ h2, look_succ h3, look_succ h4,
        look_code h5 (by simp only [List.length_cons] at hs; omega)]
      exact (edge_shift _ _ _).symm

/-- Tick off the numbers of a list, none twice, starting from the ticks in `acc`. -/
def tick : List Nat → Nat → Option Nat
  | [], acc => some acc
  | s :: L, acc => if (acc >>> s) % 2 == 0 then tick L (acc ||| 1 <<< s) else none

theorem odd_bit (acc s : Nat) : ((acc >>> s) % 2 == 0) = !acc.testBit s := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (acc / 2 ^ s) with h | h <;> simp [h]

theorem tick_spec : ∀ {L : List Nat} {acc e : Nat}, tick L acc = some e →
    L.Nodup ∧ (∀ s ∈ L, acc.testBit s = false) ∧ ∀ i, e.testBit i = true ↔ acc.testBit i = true ∨ i ∈ L
  | [], acc, e, h => by simp only [tick, Option.some.injEq] at h; subst h; simp
  | s :: L, acc, e, h => by
    simp only [tick, odd_bit] at h
    split at h
    · next hs =>
      have hs : acc.testBit s = false := by simpa using hs
      obtain ⟨h1, h2, h3⟩ := tick_spec h
      have bit : ∀ i, (acc ||| 1 <<< s).testBit i = (acc.testBit i || decide (i = s)) := by
        intro i
        rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        congr 1; simp only [eq_comm]
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, h1⟩, ?_, fun i => ?_⟩
      · have := h2 s hm; rw [bit] at this; simp at this
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact hs
        · have := h2 i hi; rw [bit] at this; simp at this; exact this.1
      · rw [h3 i, bit]; simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, or_assoc]
    · contradiction

theorem tick_range {L : List Nat} {m : Nat} (h : tick L 0 = some (2 ^ m - 1)) : L.Perm (List.range m) := by
  obtain ⟨h1, _, h3⟩ := tick_spec h
  refine (List.perm_ext_iff_of_nodup h1 List.nodup_range).mpr fun i => ?_
  have := h3 i
  rw [Nat.testBit_two_pow_sub_one] at this
  simp at this; rw [List.mem_range]; exact this.symm

/-- The end of an edge at a place, as `Coloured.ends` lists it. -/
def endBits (b : Bool × Bool × Bool) (k : Nat) : Bool × Bool :=
  match b, k with
  | (w, o, _), 0 => (w, o)
  | (w, _, p), 1 => (!w, p)
  | (w, o, _), 2 => (w, !o)
  | (w, _, p), _ => (!w, !p)

def endAt (bits : Bits) (s : Nat) : Bool × Bool := endBits (bits.getD (s / 4) (false, false, false)) (s % 4)

theorem ends_range : ∀ {d : Diagram} {bits : Bits}, bits.length = d.length →
    allEnds (paint d bits) = (List.range (4 * d.length)).map fun s => (edge d s, endAt bits s)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (a, b, c, e) :: d, (w, o, p) :: bits, h => by
    have ih := ends_range (d := d) (bits := bits) (by simpa using h)
    have e1 : allEnds (paint ((a, b, c, e) :: d) ((w, o, p) :: bits)) =
        [(a, w, o), (b, !w, p), (c, w, !o), (e, !w, !p)] ++ allEnds (paint d bits) := rfl
    rw [e1, ih, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm, List.range_add, List.map_append,
      List.map_map]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp]
    have h1 : edge ((a, b, c, e) :: d) (4 + s) = edge d s := by rw [Nat.add_comm]; exact edge_shift _ _ _
    have h2 : endAt ((w, o, p) :: bits) (4 + s) = endAt bits s := by
      simp only [endAt, show (4 + s) / 4 = s / 4 + 1 by omega, show (4 + s) % 4 = s % 4 by omega]; rfl
    rw [h1, h2]

/-- Out of each crossing opposite to where the knot came in, and into the next. The colours alternate. -/
def runs (N : Nat) (bits : Bits) (x : Nat) : List Nat → Bool
  | s :: t :: W => look N (round s 2) == look N t && endAt bits s == (!(endAt bits t).1, true) && runs N bits x (t :: W)
  | [s] => look N (round s 2) == look N x && endAt bits s == (!(endAt bits x).1, true)
  | [] => false

def turnsRound (N : Nat) (first : Nat) : List Nat → Bool
  | s :: t :: rest => look N (round s 1) == look N t && round s 1 != t && turnsRound N first (t :: rest)
  | [s] => look N (round s 1) == look N first && round s 1 != first
  | [] => false

def quick (d : Diagram) (L : Layout) : Bool :=
  let N := code d
  let full := some (2 ^ (4 * d.length) - 1)
  (labels d).all (· < 256) && L.bits.length == d.length && runs N L.bits (L.walk.headD 0) L.walk &&
    tick (L.walk ++ L.walk.map (round · 2)) 0 == full && (tick (L.walk.map (look N)) 0).isSome &&
    L.faces.all (fun f => turnsRound N (f.headD 0) f) && tick L.faces.flatten 0 == full &&
    L.faces.length == d.length + 2

theorem turns_goes {d : Diagram} (h : ∀ x ∈ labels d, x < 256) {x : Nat} (hx : x < 4 * d.length) :
    ∀ {W : List Nat}, (∀ s ∈ W, s < 4 * d.length) → turnsRound (code d) x W = true → goesRound d x W = true
  | [], _, h => by simp [turnsRound] at h
  | [s], hW, hh => by
    have := hW s (by simp)
    simp only [turnsRound, goesRound] at hh ⊢
    rwa [look_code h (by simp only [round]; omega), look_code h hx] at hh
  | s :: t :: W, hW, hh => by
    have h1 := hW s (by simp); have h2 := hW t (by simp)
    simp only [turnsRound, goesRound, Bool.and_eq_true] at hh ⊢
    rw [look_code h (by simp only [round]; omega), look_code h h2] at hh
    exact ⟨hh.1, turns_goes h hx (fun s hs => hW s (List.mem_cons_of_mem _ hs)) hh.2⟩

/-- What `runs` says about the ends where the knot leaves a crossing. -/
theorem runs_spec {d : Diagram} (h : ∀ x ∈ labels d, x < 256) {bits : Bits} {x : Nat} (hx : x < 4 * d.length) :
    ∀ {s : Nat} {W : List Nat}, (∀ y ∈ s :: W, y < 4 * d.length) → runs (code d) bits x (s :: W) = true →
    follows d (s :: W) = true ∧
      (s :: W).map (fun y => (edge d (round y 2), endAt bits (round y 2))) =
        (W ++ [x]).map (fun y => opposite (edge d y, (endAt bits y).1, true)) ∧
      ∀ y ∈ s :: W, (endAt bits y).2 = true := by
  have key : ∀ s y, endAt bits s = (!(endAt bits y).1, true) →
      endAt bits (round s 2) = (!(endAt bits y).1, false) := by
    intro s y hh
    rcases hb : bits.getD (s / 4) (false, false, false) with ⟨w, o, p⟩
    have e1 : (round s 2) % 4 = (s % 4 + 2) % 4 := by simp only [round]; omega
    simp only [endAt, round_div, e1, hb] at hh ⊢
    have : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
    rcases this with h4 | h4 | h4 | h4 <;> rw [h4] at hh ⊢ <;> simp only [endBits, Prod.mk.injEq] at hh ⊢ <;>
      simp [hh.1, hh.2]
    · simpa using hh.2
    · simpa using hh.2
  intro s W
  induction W generalizing s with
  | nil =>
    intro hW hh
    have h1 := hW s (by simp)
    simp only [runs, Bool.and_eq_true, beq_iff_eq] at hh
    rw [look_code h (by simp only [round]; omega), look_code h hx] at hh
    refine ⟨by simp only [follows, decide_eq_true_eq]; omega, ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.nil_append, opposite, hh.1, key s x hh.2, Bool.not_true]
    · intro y hy; simp only [List.mem_singleton] at hy; subst hy; rw [hh.2]
  | cons t W ih =>
    intro hW hh
    have h1 := hW s (by simp); have h2 := hW t (by simp)
    simp only [runs, Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨⟨h3, h4⟩, h5⟩ := hh
    rw [look_code h (by simp only [round]; omega), look_code h h2] at h3
    obtain ⟨i1, i2, i3⟩ := ih (fun y hy => hW y (List.mem_cons_of_mem _ hy)) h5
    refine ⟨?_, ?_, ?_⟩
    · simp only [follows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact ⟨⟨by omega, h3⟩, i1⟩
    · rw [List.map_cons, i2, List.cons_append, List.map_cons]
      simp only [opposite, h3, key s t h4, Bool.not_true]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [h4]
      · exact i3 y hy

theorem both_split (E : List End) : (both E).Perm (E ++ E.map opposite) := by
  induction E with
  | nil => exact .refl _
  | cons h E ih =>
    show (h :: opposite h :: both E).Perm (h :: (E ++ opposite h :: E.map opposite))
    exact ((ih.cons _).trans List.perm_middle.symm).cons _

theorem good_of_quick {d : Diagram} {L : Layout} (h : quick d L = true) : Good d L.bits := by
  simp only [quick, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have pW := tick_range h4
  have pF := tick_range h7
  obtain ⟨e, h5⟩ := Option.isSome_iff_exists.mp h5
  have hW : ∀ s ∈ L.walk, s < 4 * d.length := fun s hs =>
    List.mem_range.mp (pW.mem_iff.mp (List.mem_append_left _ hs))
  cases hL : L.walk with
  | nil => rw [hL] at h3; simp [runs] at h3
  | cons x W =>
  rw [hL] at h3 h5 pW hW
  have hx := hW x (by simp)
  obtain ⟨r1, r2, r3⟩ := runs_spec h1 hx hW h3
  let f : Nat → End := fun s => (edge d s, endAt L.bits s)
  let E := (x :: W).map f
  have eE : (x :: W).map (fun y => (edge d y, (endAt L.bits y).1, true)) = E :=
    List.map_congr_left fun y hy => by
      show _ = (edge d y, endAt L.bits y); rw [← r3 y hy]
  refine ⟨h2, ⟨E, x :: W, ?_, ?_, ?_, r1, ?_⟩, ⟨L.faces, h8, pF, fun g hg => ?_⟩⟩
  · rw [ends_range h2]
    refine (pW.symm.map f).trans (.trans ?_ (both_split E).symm)
    rw [List.map_append, List.map_map]
    refine List.Perm.append_left _ ?_
    show ((x :: W).map fun y => (edge d (round y 2), endAt L.bits (round y 2))).Perm _
    rw [r2, ← eE, List.map_map]
    exact (List.perm_append_comm (l₁ := W) (l₂ := [x])).map _
  · have := (tick_spec h5).1
    have e2 : (x :: W).map (look (code d)) = E.map (·.1) := by
      simp only [E, List.map_map]
      exact List.map_congr_left fun y hy => look_code h1 (hW y hy)
    rwa [e2] at this
  · intro y hy
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map_of_mem hs
  · intro i hi
    have at' : ∀ k < 4, 4 * i + k ∈ x :: W ∨ 4 * i + (k + 2) % 4 ∈ x :: W := by
      intro k hk
      have := pW.mem_iff.mpr (List.mem_range.mpr (show 4 * i + k < 4 * d.length by omega))
      rcases List.mem_append.mp this with h | h
      · exact .inl h
      · obtain ⟨s, hs, hsk⟩ := List.mem_map.mp h
        right
        have : s = 4 * i + (k + 2) % 4 := by simp only [round] at hsk; omega
        rwa [← this]
    exact ⟨at' 0 (by omega), at' 1 (by omega)⟩
  · have := h6 g hg
    cases g with
    | nil => simp [turnsRound] at this
    | cons y g =>
      have hm : ∀ s ∈ y :: g, s < 4 * d.length := fun s hs => List.mem_range.mp
        (pF.mem_iff.mp (List.mem_flatten.mpr ⟨_, hg, hs⟩))
      exact turns_goes h1 (hm y (by simp)) hm this

/-! ## Finding layouts

Nothing here has to be trusted or proved, because `quick` tests every layout. -/

/-- The place at the other end of the edge, for every place. `seen` holds the first place of each edge. -/
def joins (N : Nat) : List Nat → Nat → Nat → Nat
  | [], _, es => es
  | s :: rest, seen, es =>
    let x := look N s
    let y := look seen x
    if y == 0 then joins N rest (seen + (s + 1) <<< (8 * x)) es
    else joins N rest seen (es + (y - 1) <<< (8 * s) + s <<< (8 * (y - 1)))

def walkFrom (es : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, s => s :: walkFrom es n (look es (round s 2))

def faceFrom (es start : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, s =>
    let t := look es (round s 1)
    if t == start then [s] else s :: faceFrom es start n t

def ticks : List Nat → Nat → Nat
  | [], acc => acc
  | s :: L, acc => ticks L (acc ||| 1 <<< s)

def facesFrom (es size : Nat) : List Nat → Nat → List (List Nat)
  | [], _ => []
  | s :: rest, seen =>
    if (seen >>> s) % 2 == 1 then facesFrom es size rest seen
    else
      let f := faceFrom es s size s
      f :: facesFrom es size rest (ticks f seen)

/-- The crossings that the knot enters first from below after an even number of steps. -/
def whites : List Nat → Bool → Nat → Nat
  | [], _, acc => acc
  | s :: W, even, acc => whites W (!even) (if even && s % 2 == 0 then acc ||| 1 <<< (s / 4) else acc)

def findLayout (d : Diagram) : Layout :=
  let m := 4 * d.length
  let es := joins (code d) (List.range m) 0 0
  let w := walkFrom es (2 * d.length) 0
  let ins := ticks w 0
  let ws := whites w true 0
  { bits := (List.range d.length).map fun i =>
      ((ws >>> i) % 2 == 1, (ins >>> (4 * i)) % 2 == 1, (ins >>> (4 * i + 1)) % 2 == 1)
    walk := w
    faces := facesFrom es m (List.range m) 0 }

end KnotCert
