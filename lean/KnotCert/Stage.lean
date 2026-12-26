import KnotCert.StepLaw
import KnotCert.Chio

/-!
# The step law for a given diagram

A `Stage` is a diagram around a free spot with one crossing to change, together with the numbers that `Stage.ok` checks by
computing two determinants before the change and two after it. `Stage.holds` says what follows for every row in the spot.
-/

namespace KnotCert

/-- The first `n` rows and columns as lists. -/
def table (n : Nat) (M : Matrix) : List (List Int) := (List.range n).map fun i => (List.range n).map (M i)

theorem det_table (n : Nat) (M : Matrix) : det n (entry (table n M)) = det n M :=
  det_congr fun i hi j hj => by
    simp [entry, table, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, List.getElem?_range hj]

def detIs (n : Nat) (M : Matrix) (x : Int) : Bool :=
  let (y, d) := chio n (table n M)
  d != 0 && y == d * x

theorem detIs_spec {n : Nat} {M : Matrix} {x : Int} (h : detIs n M x = true) : det n M = x := by
  simp only [detIs, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  have := chio_spec n (table n M) (by simp [table]) fun s hs => by
    simp only [table, List.mem_map] at hs; obtain ⟨i, _, rfl⟩ := hs; simp
  rw [det_table, h.2] at this
  exact Int.eq_of_mul_eq_mul_left h.1 this

def lineOk (A : List Coloured) (f : Nat → Nat) (n l h : Nat) (a b : Int) : Bool :=
  detIs n (reduced A f) b && detIs n (bump (reduced A f) 1 fun i => region f i l - region f i h) (a + b)

theorem line_of_ok {A : List Coloured} {f : Nat → Nat} {n l h : Nat} {a b : Int} (H : lineOk A f n l h a b = true) :
    Line A f n l h a b := by
  simp only [lineOk, Bool.and_eq_true] at H
  have h0 := detIs_spec H.1
  have h1 := detIs_spec H.2
  rw [det_bump, h0] at h1
  intro g u r t ls bs h2 h3 h4 h5 h6 h7
  rw [det_with_row n h2 h3 h4 h5 h6 h7, goeritzDet, h0]
  have : climb n (reduced A f) (fun i => region f i l - region f i h) = a := by omega
  rw [this]

/-- Paths along the white regions, one for each number. -/
def regionsOk (A : List Coloured) (f : Nat → Nat) (n : Nat) (paths : List (List Nat)) : Bool :=
  A.all (fun C => (if C.white then f C.a == f C.b && f C.c == f C.d else f C.b == f C.c && f C.d == f C.a) &&
    decide (f C.a ≤ n) && decide (f C.c ≤ n) && (paths.getD (f C.a) []).contains C.a && (paths.getD (f C.c) []).contains C.c) &&
  (List.range (n + 1)).all (fun i => A.any fun C => f C.a == i || f C.c == i) &&
  paths.all (isPath (corners true A))

theorem path_same {β : Type} {g : Nat → β} {pairs : List (Nat × Nat)} (h : ∀ x ∈ pairs, g x.1 = g x.2) :
    ∀ (x : Nat) (L : List Nat), isPath pairs (x :: L) = true → ∀ y ∈ x :: L, g y = g x
  | x, [], _, y, hy => by simp at hy; rw [hy]
  | x, z :: L, hp, y, hy => by
    simp only [isPath, Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hp
    have hz : g z = g x := by
      rcases hp.1 with h1 | h1
      · exact (h _ h1).symm
      · exact h _ h1
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · rw [path_same h z L hp.2 y hy, hz]

theorem regions_of_ok {A : List Coloured} {f : Nat → Nat} {n : Nat} {paths : List (List Nat)}
    (H : regionsOk A f n paths = true) : Regions A f n := by
  simp only [regionsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at H
  obtain ⟨⟨h1, h2⟩, h3⟩ := H
  refine ⟨fun C hC => ?_, fun i hi => h2 i (by omega), fun C hC => ⟨(h1 C hC).1.1.1.2, (h1 C hC).1.1.2⟩, ?_⟩
  · have := (h1 C hC).1.1.1.1; split at this <;> simp_all
  · intro g hg C hC D hD x hx y hy hxy
    have place : ∀ C ∈ A, ∀ x ∈ [C.a, C.c], x ∈ paths.getD (f x) [] := fun C hC x hx => by
      have := h1 C hC
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simpa using this.1.2
      · simpa using this.2
    have hc : ∀ p ∈ corners true A, g p.1 = g p.2 := fun p hp => by
      obtain ⟨C, hC, hp⟩ := List.mem_flatMap.mp hp
      have := hg C hC
      cases hw : C.white <;> simp [hw] at hp this <;> rcases hp with rfl | rfl <;> simp_all
    have px := place C hC x hx
    have py := place D hD y hy
    rw [← hxy] at py
    match hP : paths.getD (f x) [], px, py with
    | z :: L, px, py =>
      have ok : isPath (corners true A) (z :: L) = true := h3 _ (by
        rw [← hP, List.getD_eq_getElem?_getD]
        rcases Nat.lt_or_ge (f x) paths.length with h | h
        · rw [List.getElem?_eq_getElem h]; exact List.getElem_mem h
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at hP; simp at hP)
      rw [path_same hc z L ok x px, path_same hc z L ok y py]

/-- A diagram around a free spot with the ends `l`, `h` on the left and `r`, `t` on the right, below and above. The crossing
`at'` will be changed. The rest is evidence: a colouring before and after, the white region beside each edge, a path along each region, and
the determinants `a m + b` and `a' m + b'`. -/
structure Stage where
  rest : Diagram
  at' : Nat
  ends : Nat × Nat × Nat × Nat
  whites : List Bool
  regions : List Nat
  top : Nat
  paths : List (List Nat)
  before : Int × Int
  after : Int × Int
  root : Int

namespace Stage
variable (S : Stage)

def f : Nat → Nat := fun e => S.regions.getD e 0
/-- The coloured diagram. The directions of the strands play no role here. -/
def coloured : List Coloured := paint S.rest (S.whites.map (·, true, true))
/-- The coloured diagram after the change, drawn as `change` does it. -/
def changed : List Coloured := paint (change S.rest S.at') ((S.whites.modify S.at' (!·)).map (·, true, true))

def ok : Bool :=
  let (l, h, r, t) := S.ends
  S.whites.length == S.rest.length && decide (S.at' < S.rest.length) &&
  regionsOk S.coloured S.f S.top S.paths && regionsOk S.changed S.f S.top S.paths &&
  S.f r == S.f l && S.f t == S.f h &&
  lineOk S.coloured S.f S.top l h S.before.1 S.before.2 && lineOk S.changed S.f S.top l h S.after.1 S.after.2 &&
  ((S.before.1 * S.after.2 - S.after.1 * S.before.2).natAbs == 2 * (S.root.natAbs * S.root.natAbs))

/-- What a stage says: the numbering is that of the white regions, the regions below and above the spot are white, the determinant is `a m + b`
for every row before the change and `a' m + b'` after it, and `|a b' - a' b| = 2 t²`. -/
def Holds : Prop :=
  Regions S.coloured S.f S.top ∧ Regions S.changed S.f S.top ∧
  S.f S.ends.2.2.1 = S.f S.ends.1 ∧ S.f S.ends.2.2.2 = S.f S.ends.2.1 ∧
  Line S.coloured S.f S.top S.ends.1 S.ends.2.1 S.before.1 S.before.2 ∧
  Line S.changed S.f S.top S.ends.1 S.ends.2.1 S.after.1 S.after.2 ∧
  (S.before.1 * S.after.2 - S.after.1 * S.before.2).natAbs = 2 * (S.root.natAbs * S.root.natAbs)

theorem holds {S : Stage} (H : S.ok = true) : S.Holds := by
  obtain ⟨rest, at', ⟨l, h, r, t⟩, whites, regions, top, paths, before, after, root⟩ := S
  simp only [ok, Bool.and_eq_true, beq_iff_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := H
  exact ⟨regions_of_ok h1, regions_of_ok h2, h3, h4, line_of_ok h5, line_of_ok h6, h7⟩

/-- Two stages follow each other if the determinants after the change are those of the next stage, up to one sign. -/
def followed (S T : Stage) : Bool := S.after == T.before || S.after == (-T.before.1, -T.before.2)

/-- A route: every stage checks, each follows the one before, and at the end the determinant is 1 or -1 for every row. -/
def route : List Stage → Bool
  | [] => true
  | [S] => S.ok && S.after.1 == 0 && S.after.2.natAbs == 1
  | S :: T :: L => S.ok && S.followed T && route (T :: L)

theorem route_holds : ∀ {L : List Stage}, route L = true → ∀ S ∈ L, S.Holds
  | [], _, S, hS => by simp at hS
  | [T], h, S, hS => by
    simp only [route, Bool.and_eq_true] at h
    rw [List.mem_singleton.mp hS]; exact holds h.1.1
  | T :: U :: L, h, S, hS => by
    simp only [route, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hS with rfl | hS
    · exact holds h.1.1
    · exact route_holds h.2 S hS

end Stage

end KnotCert
