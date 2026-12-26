import KnotCert.Diagram

/-!
# Colouring and orienting a diagram

The faces of a planar knot diagram can be coloured like a chessboard, and the
knot can be given a direction. A certificate supplies both as a `Layout`, and
`Layout.fits` checks it. The faces count shows that the diagram is planar.
-/

namespace KnotCert

/-- A crossing read counterclockwise from some edge `a`. -/
structure Coloured where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  /-- the strand from `a` to `c` is the under strand -/
  under : Bool
  /-- the corner between `a` and `b` is white -/
  white : Bool
  /-- the knot runs from `a` to `c` -/
  ac : Bool
  /-- the knot runs from `b` to `d` -/
  bd : Bool
  deriving DecidableEq

def sg (b : Bool) : Int := if b then 1 else -1

namespace Coloured

/-- Each edge has a white face on exactly one side ... -/
def sides (C : Coloured) (g : Nat → Int) : Int := sg C.white * (g C.a - g C.b + g C.c - g C.d)
/-- ... and runs out of one crossing into the next. -/
def flow (C : Coloured) (g : Nat → Int) : Int :=
  sg C.ac * (g C.a - g C.c) + sg C.bd * (g C.b - g C.d)

end Coloured

def total (f : Coloured → Int) : List Coloured → Int
  | [] => 0
  | C :: R => f C + total f R

/-- Test function for one label. -/
def at_ (n : Nat) : Nat → Int := fun m => if m = n then 1 else 0

/-- What it takes to see that a PD code is a planar diagram of a knot. Places are
numbered `4 * crossing + slot`. A certificate supplies this and Lean checks it. -/
structure Layout where
  /-- `white`, `ac` and `bd` for each crossing -/
  bits : List (Bool × Bool × Bool)
  /-- the places where the knot enters a crossing, in the order it runs -/
  walk : List Nat
  /-- the corners of each face, going round it. A corner is named by the place it starts at -/
  faces : List (List Nat)

/-- The crossings of `d` as listed, coloured and directed. -/
def paint : Diagram → List (Bool × Bool × Bool) → List Coloured
  | (a, b, c, d) :: rest, (w, o, p) :: bits => ⟨a, b, c, d, true, w, o, p⟩ :: paint rest bits
  | _, _ => []

/-- One end of an edge at a crossing: the edge, whether the corner after it is
white, and whether the knot enters there. -/
abbrev End := Nat × Bool × Bool

def Coloured.ends (C : Coloured) : List End :=
  [(C.a, C.white, C.ac), (C.b, !C.white, C.bd), (C.c, C.white, !C.ac), (C.d, !C.white, !C.bd)]

def opposite (h : End) : End := (h.1, !h.2.1, !h.2.2)

/-- Pair every end with the opposite end of the same edge, and list the edges. -/
def pairUp : Nat → List End → Option (List End)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, h :: rest =>
    if rest.contains (opposite h) then (pairUp fuel (rest.erase (opposite h))).map (h :: ·)
    else none

def distinct : List Nat → Bool
  | [] => true
  | x :: rest => !rest.contains x && distinct rest

/-- The edge at a place. -/
def edge (d : Diagram) (s : Nat) : Nat :=
  match d.getD (s / 4) (0, 0, 0, 0), s % 4 with
  | (a, _, _, _), 0 => a
  | (_, b, _, _), 1 => b
  | (_, _, c, _), 2 => c
  | (_, _, _, e), _ => e

/-- The place `k` slots further round the same crossing. -/
def round (s k : Nat) : Nat := s / 4 * 4 + (s + k) % 4

/-- Leaving each crossing opposite to where it came in, the knot next enters at the
following place of the list. -/
def follows (d : Diagram) : List Nat → Bool
  | s :: t :: rest => s / 4 < d.length && edge d (round s 2) == edge d t && follows d (t :: rest)
  | [s] => s / 4 < d.length
  | [] => true

/-- Going round the face, each corner is followed by the one across the edge. -/
def goesRound (d : Diagram) (first : Nat) : List Nat → Bool
  | s :: t :: rest => edge d (round s 1) == edge d t && round s 1 != t && goesRound d first (t :: rest)
  | [s] => edge d (round s 1) == edge d first && round s 1 != first
  | [] => false

def bitSum : List Nat → Nat
  | [] => 0
  | s :: rest => 2 ^ s + bitSum rest

/-- `d` is a planar diagram of a knot, or the round unknot `[]`:
* every edge has two ends, and the colours and directions there agree,
* one walk along the knot meets every edge,
* the faces use every corner exactly once, and there are two more than crossings. -/
def Layout.fits (L : Layout) (d : Diagram) : Bool :=
  let ends := (paint d L.bits).flatMap Coloured.ends
  L.bits.length == d.length &&
  (match pairUp ends.length ends with
    | none => false
    | some edges => distinct (edges.map (·.1)) &&
        edges.all fun h => (L.walk.map (edge d)).contains h.1) &&
  follows d L.walk &&
  L.faces.all (fun f => goesRound d (f.headD 0) f) &&
  (d.isEmpty || L.faces.length == d.length + 2) &&
  L.faces.flatten.length == 4 * d.length &&
  bitSum L.faces.flatten + 1 == 2 ^ (4 * d.length)

/-- The pairs of edges beside each corner whose colour bit is `w`. -/
def corners (w : Bool) (A : List Coloured) : List (Nat × Nat) :=
  A.flatMap fun C => if C.white == w then [(C.a, C.b), (C.c, C.d)] else [(C.b, C.c), (C.d, C.a)]

/-- The edges of the path are joined by corners in the list. -/
def isPath (pairs : List (Nat × Nat)) : List Nat → Bool
  | x :: y :: rest => (pairs.contains (x, y) || pairs.contains (y, x)) && isPath pairs (y :: rest)
  | _ => true

/-- Before removing a two-sided face: the regions beyond its two ends must be
different, or the diagram would fall apart. The path goes round one of them, from
one edge of the first crossing to the other, without using the two crossings. -/
def keepsTogether (d : Diagram) (L : Layout) (path : List Nat) : Move → Bool
  | .r2 i r j _ =>
    let A := paint d L.bits
    match A[i]? with
    | none => false
    | some C =>
      path.head? == some (edge d (4 * i + (r + 2) % 4)) &&
      path.getLast? == some (edge d (4 * i + (r + 3) % 4)) &&
      isPath (corners (C.white == (r % 2 == 0)) ((A.eraseIdx (max i j)).eraseIdx (min i j))) path
  | _ => true

end KnotCert
