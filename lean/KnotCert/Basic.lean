import KnotCert.Colouring

/-!
# Unknotting sequences as certificates

`Unknots d n` says that `d` can be undone with at most `n` crossing changes and
any number of Reidemeister moves. `check_sound` turns a finite certificate into
a proof of it, and the Lean kernel evaluates the check.
-/

namespace KnotCert

/-- Planar knot diagrams joined by Reidemeister moves, in either direction, and
relabelling. -/
inductive Equivalent : Diagram → Diagram → Prop
  | refl (d) : Equivalent d d
  | move {d e} (m : Move) (L L' : Layout) (path : List Nat) : L.fits d = true → L'.fits e = true →
      keepsTogether d L path m = true → applyMove d m = some e → Equivalent d e
  | relabel {d e} (w) : sameDiagram d e w = true → Equivalent d e
  | symm {d e} : Equivalent d e → Equivalent e d
  | trans {d e f} : Equivalent d e → Equivalent e f → Equivalent d f

/-- `d` becomes the round unknot after at most `n` crossing changes, each made
in any diagram reachable by Reidemeister moves. -/
inductive Unknots : Diagram → Nat → Prop
  | round (n) : Unknots [] n
  | equivalent {d e n} : Equivalent d e → Unknots e n → Unknots d n
  | change {d n} (i) : Unknots (change d i) n → Unknots d (n + 1)

/-- Each step brings the layout of the diagram it leads to. -/
inductive Step
  | move (m : Move) (L : Layout) (path : List Nat)
  /-- Go to `e`, from which `m` leads back to the current diagram. -/
  | undo (m : Move) (e : Diagram) (L : Layout) (path : List Nat)
  | relabel (w : List (Nat × Nat)) (e : Diagram) (L : Layout)
  | change (i : Nat) (L : Layout)

/-- The steps lead from `d` with `n` changes to spare to `e` with `m` to spare. `L`
has already been checked to fit `d`. -/
def check : Diagram → Layout → List Step → Nat → Diagram → Nat → Bool
  | d, _, [], n, f, k => decide (d = f) && n == k
  | d, L, .move m L' path :: rest, n, f, k =>
    match applyMove d m with
    | some e => L'.fits e && keepsTogether d L path m && check e L' rest n f k
    | none => false
  | d, _, .undo m e L' path :: rest, n, f, k =>
    L'.fits e && keepsTogether e L' path m && decide (applyMove e m = some d) &&
      check e L' rest n f k
  | d, _, .relabel w e L' :: rest, n, f, k => L'.fits e && sameDiagram d e w && check e L' rest n f k
  | _, _, .change _ _ :: _, 0, _, _ => false
  | d, _, .change i L' :: rest, n + 1, f, k => L'.fits (change d i) && check (change d i) L' rest n f k

theorem check_sound : ∀ {c : List Step} {d : Diagram} {L : Layout} {n : Nat} {f : Diagram} {k : Nat},
    L.fits d = true → check d L c n f k = true → Unknots f k → Unknots d n
  | [], d, _, n, f, k, _, h, hf => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hf
  | .move m L' path :: rest, d, L, n, f, k, hd, h, hf => by
    unfold check at h
    split at h
    · next e he =>
      simp only [Bool.and_eq_true] at h
      exact .equivalent (.move m L L' path hd h.1.1 h.1.2 he) (check_sound h.1.1 h.2 hf)
    · contradiction
  | .undo m e L' path :: rest, d, L, n, f, k, hd, h, hf => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .equivalent (.symm (.move m L' L path h.1.1.1 hd h.1.1.2 h.1.2))
      (check_sound h.1.1.1 h.2 hf)
  | .relabel w e L' :: rest, d, _, n, f, k, _, h, hf => by
    simp only [check, Bool.and_eq_true] at h
    exact .equivalent (.relabel w h.1.2) (check_sound h.1.1 h.2 hf)
  | .change i L' :: rest, d, _, 0, _, _, _, h, _ => by simp [check] at h
  | .change i L' :: rest, d, _, n + 1, f, k, _, h, hf => by
    simp only [check, Bool.and_eq_true] at h
    exact .change i (check_sound h.1 h.2 hf)

/-- However the summands are undone separately, the sum can be undone faster. -/
def Fails (d e s : Diagram) : Prop :=
  ∃ n, Unknots s n ∧ ∀ a b, Unknots d a → Unknots e b → n < a + b

end KnotCert
