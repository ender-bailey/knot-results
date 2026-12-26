import KnotCert.Lower

/-! Small checks that the definitions accept and reject what they should. -/

namespace KnotCert

def trefoil : Diagram := [(1, 5, 2, 4), (3, 1, 4, 6), (5, 3, 6, 2)]

def trefoilLayout : Layout :=
  ⟨[(true, true, false), (true, true, false), (true, true, false)], [0, 11, 4, 3, 8, 7],
   [[0, 8, 4], [5, 3], [1, 11], [2, 6, 10], [9, 7]]⟩

example : isKnotDiagram trefoil = true := by decide +kernel
example : isKnotDiagram (connectedSum trefoil (mirror trefoil)) = true := by decide +kernel
theorem trefoil_fits : trefoilLayout.fits trefoil = true := by decide +kernel
-- a wrong colour, a wrong direction, or two faces run together are noticed
example : { trefoilLayout with bits := [(false, true, false), (true, true, false), (true, true, false)]
  }.fits trefoil = false := by decide +kernel
example : { trefoilLayout with bits := [(true, false, false), (true, true, false), (true, true, false)]
  }.fits trefoil = false := by decide +kernel
example : { trefoilLayout with faces := [[0, 8, 4], [5, 3, 1, 11], [2, 6, 10], [9, 7]]
  }.fits trefoil = false := by decide +kernel
-- the Hopf link has two components
example : isKnotDiagram [(1, 3, 2, 4), (3, 1, 4, 2)] = false := by decide +kernel

def undo : List Step :=
  [.change 0 ⟨[(true, true, true), (false, false, true), (false, false, true)], [0, 6, 9, 1, 5, 10],
    [[0, 11], [8, 4, 3], [1, 6, 10], [2, 5], [9, 7]]⟩,
    .move (.r2 0 0 2 3) ⟨[(true, true, false)], [0, 3], [[0], [1, 3], [2]]⟩ [4, 1], .move (.r1 0 0) ⟨[], [], []⟩ []]

/-- One crossing change undoes the trefoil: a two-sided face, then a kink. -/
theorem trefoil_unknots : Unknots trefoil 1 :=
  check_sound (c := undo) (f := []) trefoil_fits (by decide +kernel) (.round 0)

/-- And it is needed. -/
theorem trefoil_needs {n : Nat} (h : Unknots trefoil n) : 1 ≤ n := by
  exact Lower.needs_3_1 h

-- no two-sided face can be removed from the trefoil itself
example : (List.range 3).all (fun i => (List.range 3).all fun j => (List.range 4).all fun r =>
    (List.range 4).all fun s => (applyMove trefoil (.r2 i r j s)).isNone) = true := by
  decide +kernel
-- nor any kink
example : (List.range 3).all (fun i => (List.range 4).all fun r =>
    (applyMove trefoil (.r1 i r)).isNone) = true := by decide +kernel
-- a crossing change has to be paid for
example : (check trefoil trefoilLayout undo 0 [] 0) = false := by
  decide +kernel
-- the trefoil is not its mirror image by relabelling alone
example : sameDiagram trefoil trefoil [(0, 0), (1, 0), (2, 0)] = true := by decide +kernel
example : sameDiagram trefoil (mirror trefoil) [(0, 0), (1, 0), (2, 0)] = false := by
  decide +kernel

end KnotCert
