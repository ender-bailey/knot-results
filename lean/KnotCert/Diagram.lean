/-!
# Knot diagrams and moves

Knot diagrams are unoriented planar diagram (PD) codes: a crossing `(a, b, c, d)`
lists its four edges counterclockwise, with `a` and `c` on the under strand.
This is KnotInfo's convention with the orientation forgotten.

What a reader has to trust, because it is about curves in space and is not
formalised here: that `applyMove` performs genuine Reidemeister moves on planar
knot diagrams, and that such moves do not change the knot.
-/

namespace KnotCert

abbrev Crossing := Nat × Nat × Nat × Nat
abbrev Diagram := List Crossing

/-- Read the four edges starting `r` places further round. -/
def rot : Crossing → Nat → Crossing
  | c, 0 => c
  | (a, b, c, d), r + 1 => rot (b, c, d, a) r

/-- Replace edge label `old` by `new` everywhere. -/
def rename (old new : Nat) (d : Diagram) : Diagram :=
  let f := fun x => if x == old then new else x
  d.map fun (a, b, c, e) => (f a, f b, f c, f e)

/-- Over and under swap when the reading starts one place later. -/
def change (d : Diagram) (i : Nat) : Diagram := d.modify i (rot · 1)

def mirror (d : Diagram) : Diagram := d.map (rot · 1)

/-- Moves that remove crossings, and the triangle move. Each crossing is given
by its position in the list and a rotation `< 4`. An even rotation starts the
reading on the under strand. -/
inductive Move
  | r1 (i r : Nat)
  | r2 (i r j s : Nat)
  | r3 (i r j s k t : Nat)

/-- Join two edges into one. Closing up a circle is only allowed when nothing
else is left, which is the round unknot `[]`. -/
def join (keep drop : Nat) (d : Diagram) : Option Diagram :=
  if keep == drop then (if d.isEmpty then some [] else none)
  else some (rename drop keep d)

def applyMove (d : Diagram) : Move → Option Diagram
  | .r1 i r => do
    -- a kink: the edge `x` leaves the crossing and comes straight back
    let (x, x', p, q) := rot (← d[i]?) r
    guard (r < 4 && x == x')
    join p q (d.eraseIdx i)
  | .r2 i r j s => do
    -- a two-sided face with edges `x`, `y`; the strand of `x` is over (or
    -- under) at both of its corners
    let (x, y, p, q) := rot (← d[i]?) r
    let (y', x', q', p') := rot (← d[j]?) s
    guard (r < 4 && s < 4 && i != j && x == x' && y == y' && r % 2 != s % 2 && p != p')
    let rest := rename p' p ((d.eraseIdx (max i j)).eraseIdx (min i j))
    let fix := fun e => if e == p' then p else e
    join (fix q) (fix q') rest
  | .r3 i r j s k t => do
    -- a triangular face with edges `x`, `y`, `z`
    let (x, y, xA, yA) := rot (← d[i]?) r
    let (y', z, yB, zB) := rot (← d[j]?) s
    let (z', x', zC, xC) := rot (← d[k]?) t
    guard (r < 4 && s < 4 && t < 4 && i != j && j != k && i != k)
    guard (x == x' && y == y' && z == z')
    -- the strands must not pass over one another in a cycle
    guard (!(r % 2 == s % 2 && s % 2 == t % 2))
    let back := fun (c : Crossing) r => rot c ((4 - r) % 4)
    return ((d.set i (back (xC, yB, x, y) r)).set j (back (yA, zC, y, z) s)).set k
      (back (zB, xA, z, x) t)

def labels (d : Diagram) : List Nat := d.flatMap fun (a, b, c, e) => [a, b, c, e]

/-- Crossing `k` of `e` is crossing `w[k].1` of `d` read from `w[k].2`, a half
turn or none, and the edge labels correspond one to one. -/
def sameDiagram (d e : Diagram) (w : List (Nat × Nat)) : Bool :=
  let pairs := ((w.map fun (i, r) => rot (d.getD i (0, 0, 0, 0)) r) |> labels).zip (labels e)
  w.length == d.length && e.length == d.length &&
  (w.map (·.1)).isPerm (List.range d.length) &&
  w.all (fun (_, r) => r == 0 || r == 2) &&
  pairs.all fun (x, y) => pairs.all fun (x', y') => (x == x') == (y == y')

/-! ## Connected sums and sanity checks on diagrams -/

def replaceFirst (old new : Nat) : Diagram → Diagram
  | [] => []
  | (a, b, c, d) :: rest =>
    if a == old then (new, b, c, d) :: rest
    else if b == old then (a, new, c, d) :: rest
    else if c == old then (a, b, new, d) :: rest
    else if d == old then (a, b, c, new) :: rest
    else (a, b, c, d) :: replaceFirst old new rest

/-- Cut edge 1 of both diagrams and join the ends. -/
def connectedSum (d e : Diagram) : Diagram :=
  let shift := (labels d).foldl max 0
  let e := e.map fun (a, b, c, f) => (a + shift, b + shift, c + shift, f + shift)
  replaceFirst 1 (1 + shift) d ++ replaceFirst (1 + shift) 1 e

/-- Position of the other end of the edge at position `s`. -/
def otherEnd (ls : List Nat) (s : Nat) : Nat :=
  ((List.range ls.length).find? fun t => t != s && ls.getD t 0 == ls.getD s 0).getD s

def orbit (next : Nat → Nat) (start : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, s => s :: if next s == start then [] else orbit next start fuel (next s)

/-- Every edge has two ends, there is one component, and the diagram is planar
(faces = crossings + 2). -/
def isKnotDiagram (d : Diagram) : Bool :=
  let ls := labels d
  let size := ls.length
  let across := fun s => otherEnd ls (s / 4 * 4 + (s + 2) % 4)
  let round := fun s => otherEnd ls (s / 4 * 4 + (s + 1) % 4)
  let faces := (List.range size).filter fun s => (orbit round s size s).all (s ≤ ·)
  ls.all (fun x => ls.count x == 2) &&
  (orbit across 0 size 0).length == 2 * d.length &&
  faces.length == d.length + 2

end KnotCert
