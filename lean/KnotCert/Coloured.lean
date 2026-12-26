import KnotCert.Inertia
import KnotCert.Colouring

/-!
# Coloured, oriented crossings and the signature of a diagram

The faces of a knot diagram can be coloured black and white like a chessboard.
A vector gives a number to every edge, read as the number of the white face
beside it. `Space` says that edges on the same white face get the same number.
The Goeritz form sums `± (difference of the two white faces)²` over the
crossings, and Gordon and Litherland's correction turns its signature into the
signature of the knot.
-/

namespace KnotCert

namespace Coloured

def sign (C : Coloured) : Int := if C.white == C.under then 1 else -1

/-- The two edges beside each white corner carry the same number. -/
def Flat (C : Coloured) (x : Vec) : Prop :=
  if C.white then x C.a = x C.b ∧ x C.c = x C.d else x C.b = x C.c ∧ x C.d = x C.a

/-- `sign`, if the corner between the two incoming ends is black. -/
def corr (C : Coloured) : Int := if (C.ac == C.bd) == C.white then 0 else C.sign

def term (C : Coloured) (x y : Vec) : Rat := C.sign * ((x C.a - x C.c) * (y C.a - y C.c))

/-- The same crossing read from the next edge. -/
def turn (C : Coloured) : Coloured := ⟨C.b, C.c, C.d, C.a, !C.under, !C.white, C.bd, !C.ac⟩

def map (f : Nat → Nat) (C : Coloured) : Coloured :=
  { C with a := f C.a, b := f C.b, c := f C.c, d := f C.d }

/-- Optionally swap the colours and reverse the knot. -/
def flip (e o : Bool) (C : Coloured) : Coloured :=
  { C with white := C.white == e, ac := C.ac == o, bd := C.bd == o }

def Avoids (C : Coloured) (n : Nat) : Prop := C.a ≠ n ∧ C.b ≠ n ∧ C.c ≠ n ∧ C.d ≠ n

end Coloured

def goeritz : List Coloured → Vec → Vec → Rat
  | [], _, _ => 0
  | C :: R, x, y => C.term x y + goeritz R x y

def form (A : List Coloured) : Form where
  val := goeritz A
  lin x r y z := by
    induction A with
    | nil => simp only [goeritz]; grind
    | cons C R ih => simp only [goeritz, ih, Coloured.term, axpy]; grind
  symm x y := by
    induction A with
    | nil => simp [goeritz]
    | cons C R ih => simp only [goeritz, ih, Coloured.term]; grind

def Space (A : List Coloured) (x : Vec) : Prop := ∀ C ∈ A, C.Flat x

def Coherent (A : List Coloured) : Prop :=
  ∀ g, total (·.sides g) A = 0 ∧ total (·.flow g) A = 0

/-- `s` is the signature computed from the coloured diagram `A`. -/
def Signature (A : List Coloured) (s : Int) : Prop :=
  HasSig (Space A) (form A) (s + total (·.corr) A)

theorem space_closed (A : List Coloured) : Closed (Space A) := by
  intro x r y hx hy C hC
  have := hx C hC; have := hy C hC
  simp only [Coloured.Flat, axpy] at *
  split <;> simp_all

theorem space_cons {C : Coloured} {R : List Coloured} {x : Vec} :
    Space (C :: R) x ↔ C.Flat x ∧ Space R x := by simp [Space]

/-! ## Rereading and reordering -/

/-- The same diagram, listed in another order or read from other edges. -/
inductive Same : List Coloured → List Coloured → Prop
  | perm {A B} : A.Perm B → Same A B
  | turn (C R) : Same (C :: R) (C.turn :: R)
  | trans {A B C} : Same A B → Same B C → Same A C

theorem total_perm (f : Coloured → Int) {A B : List Coloured} (h : A.Perm B) :
    total f A = total f B := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]
  | swap => simp only [total]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem goeritz_perm {A B : List Coloured} (h : A.Perm B) (x y : Vec) :
    goeritz A x y = goeritz B x y := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [goeritz, ih]
  | swap => simp only [goeritz]; grind
  | trans _ _ h1 h2 => exact h1.trans h2

theorem turn_flat (C : Coloured) (x : Vec) : C.turn.Flat x ↔ C.Flat x := by
  rcases C with ⟨a, b, c, d, u, w, o, p⟩
  cases w <;> simp [Coloured.Flat, Coloured.turn] <;> grind

theorem turn_term (C : Coloured) (x : Vec) (h : C.Flat x) : C.turn.term x x = C.term x x := by
  rcases C with ⟨a, b, c, d, u, w, o, p⟩
  cases w <;> cases u <;>
    simp [Coloured.Flat, Coloured.turn, Coloured.term, Coloured.sign] at * <;> grind

theorem turn_corr (C : Coloured) : C.turn.corr = C.corr := by
  rcases C with ⟨a, b, c, d, u, w, o, p⟩
  cases u <;> cases w <;> cases o <;> cases p <;> rfl

theorem turn_sides (C : Coloured) (g) : C.turn.sides g = C.sides g := by
  rcases C with ⟨a, b, c, d, u, w, o, p⟩
  cases w <;> simp [Coloured.sides, Coloured.turn, sg] <;> omega

theorem turn_flow (C : Coloured) (g) : C.turn.flow g = C.flow g := by
  rcases C with ⟨a, b, c, d, u, w, o, p⟩
  cases o <;> cases p <;> simp [Coloured.flow, Coloured.turn, sg] <;> omega

theorem Same.coherent {A B} (h : Same A B) : Coherent A ↔ Coherent B := by
  induction h with
  | perm h => simp only [Coherent, total_perm _ h]
  | turn C R => simp only [Coherent, total, turn_sides, turn_flow]
  | trans _ _ h1 h2 => exact h1.trans h2

theorem signature_congr {A B : List Coloured} (hs : ∀ x, Space A x ↔ Space B x)
    (hf : ∀ x, Space A x → goeritz A x x = goeritz B x x)
    (hc : total (·.corr) A = total (·.corr) B) {s : Int} : Signature A s ↔ Signature B s := by
  have := (exceeds_same (F := form A) (F' := form B) (space_closed A) (space_closed B)
    Linear.id Linear.id (fun x hx => ⟨(hs x).mp hx, (hf x hx).symm⟩)
    (fun x hx => ⟨(hs x).mpr hx, hf x ((hs x).mpr hx)⟩)).hasSig (s := s + total (·.corr) A)
  simpa [Signature, hc] using this

theorem Same.signature {A B} (h : Same A B) {s : Int} : Signature A s ↔ Signature B s := by
  induction h with
  | perm h =>
    exact signature_congr
      (fun x => ⟨fun H C hC => H C (h.mem_iff.mpr hC), fun H C hC => H C (h.mem_iff.mp hC)⟩)
      (fun x _ => goeritz_perm h x x) (total_perm _ h)
  | turn C R =>
    refine signature_congr (fun x => by simp only [space_cons, turn_flat]) (fun x hx => ?_)
      (by simp only [total, turn_corr])
    simp only [goeritz, turn_term C x (space_cons.mp hx).1]
  | trans _ _ h1 h2 => exact h1.trans h2

theorem Same.flip {A B} (h : Same A B) (e o : Bool) :
    Same (A.map (·.flip e o)) (B.map (·.flip e o)) := by
  induction h with
  | perm h => exact .perm (h.map _)
  | turn C R =>
    have : (C.flip e o).turn = C.turn.flip e o := by
      rcases C with ⟨a, b, c, d, u, w, o', p⟩
      cases e <;> cases o <;> cases w <;> cases o' <;> rfl
    simp only [List.map_cons, ← this]
    exact .turn _ _
  | trans _ _ h1 h2 => exact h1.trans h2

/-! ## Changing edge labels -/

theorem total_map (f : Nat → Nat) (g : Nat → Int) (A : List Coloured) :
    total (·.sides g) (A.map (·.map f)) = total (·.sides fun n => g (f n)) A ∧
    total (·.flow g) (A.map (·.map f)) = total (·.flow fun n => g (f n)) A ∧
    total (·.corr) (A.map (·.map f)) = total (·.corr) A := by
  induction A with
  | nil => simp [total]
  | cons C R ih =>
    simp only [List.map_cons, total, ih.1, ih.2.1, ih.2.2]
    exact ⟨rfl, rfl, rfl⟩

theorem goeritz_map (f : Nat → Nat) (A : List Coloured) (x y : Vec) :
    goeritz (A.map (·.map f)) x y = goeritz A (fun n => x (f n)) (fun n => y (f n)) := by
  induction A with
  | nil => rfl
  | cons C R ih => simp only [List.map_cons, goeritz, ih]; rfl

theorem space_map (f : Nat → Nat) (A : List Coloured) (x : Vec) :
    Space (A.map (·.map f)) x ↔ Space A (fun n => x (f n)) := by
  simp [Space, Coloured.Flat, Coloured.map]

/-- Vectors that agree on the edges of `A` are the same for `A`. -/
def Agree (A : List Coloured) (x y : Vec) : Prop :=
  ∀ C ∈ A, x C.a = y C.a ∧ x C.b = y C.b ∧ x C.c = y C.c ∧ x C.d = y C.d

theorem goeritz_agree {A : List Coloured} {x x' y y' : Vec} (h : Agree A x x')
    (h' : Agree A y y') : goeritz A x y = goeritz A x' y' := by
  induction A with
  | nil => rfl
  | cons C R ih =>
    have := h C (by simp); have := h' C (by simp)
    simp only [goeritz, Coloured.term, ih (fun D hD => h D (by simp [hD]))
      (fun D hD => h' D (by simp [hD]))]
    simp_all

theorem space_agree {A : List Coloured} {x y : Vec} (h : Agree A x y) : Space A x ↔ Space A y := by
  constructor <;> intro H C hC <;> have := H C hC <;> have := h C hC <;>
    simp_all [Coloured.Flat]

theorem goeritz_zero (A : List Coloured) (y : Vec) : goeritz A (fun _ => 0) y = 0 := by
  induction A with
  | nil => rfl
  | cons C R ih => simp only [goeritz, ih, Coloured.term]; grind

theorem goeritz_zero' (A : List Coloured) (y : Vec) : goeritz A y (fun _ => 0) = 0 :=
  ((form A).symm _ _).trans (goeritz_zero A y)

theorem space_zero (A : List Coloured) : Space A (fun _ => 0) := by
  intro C _; simp [Coloured.Flat]

end KnotCert
