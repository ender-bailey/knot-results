import KnotCert.Layouts
import KnotCert.Triangle
import KnotCert.Switch
import KnotCert.Basic

/-! # Moves on plain diagrams, seen on coloured ones -/

namespace KnotCert

/-- `A` is `d` with colours and directions, up to order and where crossings are read from. -/
def Sees (A : List Coloured) (d : Diagram) : Prop := ∃ B, Same A B ∧ Plain B d

theorem Same.refl (A) : Same A A := .perm (.refl A)

theorem Same.cons {A B} (h : Same A B) (C : Coloured) : Same (C :: A) (C :: B) := by
  induction h with
  | perm h => exact .perm (h.cons C)
  | turn D R => exact .trans (.perm (.swap _ _ _)) (.trans (.turn _ _) (.perm (.swap _ _ _)))
  | trans _ _ h1 h2 => exact h1.trans h2

def turns : Nat → Coloured → Coloured
  | 0, C => C
  | n + 1, C => turns n C.turn

theorem same_turns : ∀ (n : Nat) (C : Coloured) (R), Same (C :: R) (turns n C :: R)
  | 0, _, _ => .refl _
  | n + 1, C, R => .trans (.turn C R) (same_turns n C.turn R)

theorem turns_lab : ∀ (n : Nat) (C : Coloured), (turns n C).lab = rot C.lab n
  | 0, _ => rfl
  | n + 1, C => turns_lab n C.turn

theorem turns_under : ∀ (n : Nat) (C : Coloured), (turns n C).under = (C.under == (n % 2 == 0))
  | 0, C => by simp [turns]
  | n + 1, C => by
    have h : ((n + 1) % 2 == 0) = !(n % 2 == 0) := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
        simp [h, show (n + 1) % 2 = 1 - n % 2 by omega]
    rw [turns, turns_under n C.turn, h]
    simp only [Coloured.turn]; cases C.under <;> cases (n % 2 == 0) <;> rfl

theorem turns_white : ∀ (n : Nat) (C : Coloured), (turns n C).white = (C.white == (n % 2 == 0))
  | 0, C => by simp [turns]
  | n + 1, C => by
    have h : ((n + 1) % 2 == 0) = !(n % 2 == 0) := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
        simp [h, show (n + 1) % 2 = 1 - n % 2 by omega]
    rw [turns, turns_white n C.turn, h]
    simp only [Coloured.turn]; cases C.white <;> cases (n % 2 == 0) <;> rfl

theorem turns_add : ∀ (m n : Nat) (C : Coloured), turns n (turns m C) = turns (m + n) C
  | 0, n, C => by simp [turns]
  | m + 1, n, C => by
    rw [show m + 1 + n = (m + n) + 1 by omega]; exact turns_add m n C.turn

theorem turns_four (C : Coloured) : turns 4 C = C := by
  rcases C with ⟨a, b, c, d, u, w, o, p⟩
  simp [turns, Coloured.turn]

/-! ## Flips -/

theorem flip_true (A : List Coloured) : flipAll true true A = A := by
  induction A with
  | nil => rfl
  | cons C R ih =>
    simp only [flipAll, List.map_cons] at *
    rw [ih]; congr 1
    rcases C with ⟨a, b, c, d, u, w, o, p⟩
    simp [Coloured.flip]

theorem flip_flip (e o e' o' : Bool) (A : List Coloured) :
    flipAll e' o' (flipAll e o A) = flipAll (e == e') (o == o') A := by
  simp only [flipAll, List.map_map]
  congr 1; funext C
  rcases C with ⟨a, b, c, d, u, w, q, p⟩
  simp only [Function.comp, Coloured.flip, Coloured.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · cases w <;> cases e <;> cases e' <;> rfl
  · cases q <;> cases o <;> cases o' <;> rfl
  · cases p <;> cases o <;> cases o' <;> rfl

theorem flip_coherent {A : List Coloured} (h : Coherent A) (e o : Bool) :
    Coherent (flipAll e o A) := by
  intro g
  have key : total (·.sides g) (flipAll e o A) = sg e * total (·.sides g) A ∧
      total (·.flow g) (flipAll e o A) = sg o * total (·.flow g) A := by
    clear h
    induction A with
    | nil => simp [flipAll, total]
    | cons C R ih =>
      simp only [flipAll, List.map_cons] at *
      simp only [total, ih.1, ih.2]
      have h1 : (C.flip e o).sides g = sg e * C.sides g := by
        simp only [Coloured.sides, Coloured.flip]; cases C.white <;> cases e <;> simp [sg]
      have h2 : (C.flip e o).flow g = sg o * C.flow g := by
        simp only [Coloured.flow, Coloured.flip]
        cases C.ac <;> cases C.bd <;> cases o <;> simp [sg] <;> omega
      rw [h1, h2]; constructor <;> grind
  rw [key.1, key.2, (h g).1, (h g).2]; simp

theorem Plain.flip {A d} (h : Plain A d) (e o : Bool) : Plain (flipAll e o A) d := by
  refine ⟨?_, ?_⟩
  · rw [← h.1]; simp only [flipAll, List.map_map]; rfl
  · intro C hC
    obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
    exact h.2 D hD

theorem Sees.flip {A d} (h : Sees A d) (e o : Bool) : Sees (flipAll e o A) d :=
  let ⟨_, h1, h2⟩ := h; ⟨_, h1.flip e o, h2.flip e o⟩

theorem alike_of_plain : ∀ (A B : List Coloured) (d : Diagram), Plain A d → Plain B d → Alike A B
  | [], [], _, _, _ => trivial
  | C :: A, D :: B, _, hA, hB => by
    have h1 := hA.1; have h2 := hB.1
    simp only [List.map_cons] at h1 h2
    rw [← h1, List.cons.injEq] at h2
    refine ⟨h2.1.symm, by rw [hA.2 C (by simp), hB.2 D (by simp)], ?_⟩
    exact alike_of_plain A B (A.map Coloured.lab) ⟨rfl, fun C hC => hA.2 C (by simp [hC])⟩
      ⟨h2.2, fun C hC => hB.2 C (by simp [hC])⟩
  | [], _ :: _, _, hA, hB => by have h1 := hA.1; have h2 := hB.1; rw [← h1] at h2; simp at h2
  | _ :: _, [], _, hA, hB => by have h1 := hA.1; have h2 := hB.1; rw [← h1] at h2; simp at h2

/-- All ways to colour and direct a knot diagram are flips of one. -/
theorem canonical {P A : List Coloured} {d : Diagram} (hP : Fits P d) (hs : Sees A d)
    (hA : Coherent A) : ∃ e o, Same A (flipAll e o P) := by
  obtain ⟨B, h1, h2⟩ := hs
  obtain ⟨e, o, rfl⟩ := unique (alike_of_plain P B d hP.plain h2) hP.coherent
    (h1.coherent.mp hA) hP.twice hP.connected
  exact ⟨e, o, h1⟩

/-! ## Picking crossings out of the list -/

theorem occ_perm {A B : List Coloured} (h : A.Perm B) (n : Nat) : occ n A = occ n B :=
  total_perm _ h

theorem occ_turns (n : Nat) (k : Nat) (C : Coloured) (R : List Coloured) :
    occ n (turns k C :: R) = occ n (C :: R) := by
  induction k generalizing C with
  | zero => rfl
  | succ k ih => rw [turns, ih]; simp only [occ, total, Coloured.turn]; omega

theorem erase_plain {A : List Coloured} {d : Diagram} (h : Plain A d) (i : Nat) :
    Plain (A.eraseIdx i) (d.eraseIdx i) := by
  refine ⟨?_, fun C hC => h.2 C (List.mem_of_mem_eraseIdx hC)⟩
  rw [← h.1]
  induction A generalizing i d with
  | nil => rfl
  | cons C A ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.map_cons, List.eraseIdx_cons_succ]
      rw [ih (d := A.map Coloured.lab) ⟨rfl, fun C hC => h.2 C (by simp [hC])⟩]

theorem perm_eraseIdx : ∀ (A : List Coloured) (i : Nat) (C : Coloured), A[i]? = some C →
    A.Perm (C :: A.eraseIdx i)
  | [], _, _, h => by simp at h
  | D :: A, 0, C, h => by simp at h; subst h; exact .refl _
  | D :: A, i + 1, C, h => by
    simp only [List.getElem?_cons_succ] at h
    exact ((perm_eraseIdx A i C h).cons D).trans (.swap _ _ _)

theorem set1 : ∀ (A : List Coloured) (i : Nat), i < A.length →
    ∃ R, ∀ X, (A.set i X).Perm (X :: R)
  | [], _, h => by simp at h
  | D :: A, 0, _ => ⟨A, fun _ => .refl _⟩
  | D :: A, i + 1, h => by
    obtain ⟨R, hR⟩ := set1 A i (by simpa using h)
    exact ⟨D :: R, fun X => ((hR X).cons D).trans (.swap _ _ _)⟩

theorem set2 : ∀ (A : List Coloured) (i j : Nat), i < A.length → j < A.length → i ≠ j →
    ∃ R, ∀ X Y, ((A.set i X).set j Y).Perm (X :: Y :: R)
  | [], _, _, h, _, _ => by simp at h
  | _ :: _, 0, 0, _, _, h => absurd rfl h
  | D :: A, 0, j + 1, _, h, _ => by
    obtain ⟨R, hR⟩ := set1 A j (by simpa using h)
    exact ⟨R, fun X Y => (hR Y).cons X⟩
  | D :: A, i + 1, 0, h, _, _ => by
    obtain ⟨R, hR⟩ := set1 A i (by simpa using h)
    exact ⟨R, fun X Y => ((hR X).cons Y).trans (.swap _ _ _)⟩
  | D :: A, i + 1, j + 1, hi, hj, h => by
    obtain ⟨R, hR⟩ := set2 A i j (by simpa using hi) (by simpa using hj) (by omega)
    exact ⟨D :: R, fun X Y => ((hR X Y).cons D).trans
      ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))⟩

theorem set3 : ∀ (A : List Coloured) (i j k : Nat), i < A.length → j < A.length → k < A.length →
    i ≠ j → j ≠ k → i ≠ k →
    ∃ R, ∀ X Y Z, (((A.set i X).set j Y).set k Z).Perm (X :: Y :: Z :: R)
  | [], _, _, _, h, _, _, _, _, _ => by simp at h
  | _ :: _, 0, 0, _, _, _, _, h, _, _ => absurd rfl h
  | _ :: _, _, 0, 0, _, _, _, _, h, _ => absurd rfl h
  | _ :: _, 0, _, 0, _, _, _, _, _, h => absurd rfl h
  | D :: A, 0, j + 1, k + 1, _, hj, hk, _, h, _ => by
    obtain ⟨R, hR⟩ := set2 A j k (by simpa using hj) (by simpa using hk) (by omega)
    exact ⟨R, fun X Y Z => (hR Y Z).cons X⟩
  | D :: A, i + 1, 0, k + 1, hi, _, hk, _, _, h => by
    obtain ⟨R, hR⟩ := set2 A i k (by simpa using hi) (by simpa using hk) (by omega)
    exact ⟨R, fun X Y Z => ((hR X Z).cons Y).trans (.swap _ _ _)⟩
  | D :: A, i + 1, j + 1, 0, hi, hj, _, h, _, _ => by
    obtain ⟨R, hR⟩ := set2 A i j (by simpa using hi) (by simpa using hj) (by omega)
    exact ⟨R, fun X Y Z => ((hR X Y).cons Z).trans
      ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))⟩
  | D :: A, i + 1, j + 1, k + 1, hi, hj, hk, h1, h2, h3 => by
    obtain ⟨R, hR⟩ := set3 A i j k (by simpa using hi) (by simpa using hj) (by simpa using hk)
      (by omega) (by omega) (by omega)
    exact ⟨D :: R, fun X Y Z => ((hR X Y Z).cons D).trans ((List.Perm.swap _ _ _).trans
      (((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)).cons _))⟩

theorem plain_get {A : List Coloured} {d : Diagram} (h : Plain A d) {i : Nat} {c : Crossing}
    (hi : d[i]? = some c) : ∃ C, A[i]? = some C ∧ C.lab = c ∧ C.under = true := by
  rw [← h.1, List.getElem?_map] at hi
  cases hC : A[i]? with
  | none => simp [hC] at hi
  | some C => exact ⟨C, rfl, by simpa [hC] using hi, h.2 C (List.mem_of_getElem? hC)⟩

theorem set_plain {A : List Coloured} {d : Diagram} (h : Plain A d) (i : Nat) {X : Coloured}
    {x : Crossing} (hx : X.lab = x) (hu : X.under = true) : Plain (A.set i X) (d.set i x) := by
  refine ⟨by rw [List.map_set, h.1, hx], fun C hC => ?_⟩
  rcases List.mem_or_eq_of_mem_set hC with h1 | h1
  · exact h.2 C h1
  · rw [h1]; exact hu

theorem map_plain {A : List Coloured} {d : Diagram} (h : Plain A d) (f : Nat → Nat) :
    Plain (A.map (·.map f)) (d.map fun (a, b, c, e) => (f a, f b, f c, f e)) := by
  refine ⟨by rw [← h.1]; simp only [List.map_map]; rfl, fun C hC => ?_⟩
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
  exact h.2 D hD

theorem flip_turns (n : Nat) (C : Coloured) (e o : Bool) :
    (turns n C).flip e o = turns n (C.flip e o) := by
  induction n generalizing C with
  | zero => rfl
  | succ n ih =>
    rw [turns, ih, turns]; congr 1
    rcases C with ⟨a, b, c, d, u, w, q, p⟩
    cases e <;> cases o <;> cases w <;> cases q <;> rfl

theorem flip_map (A : List Coloured) (f : Nat → Nat) (e o : Bool) :
    flipAll e o (A.map (·.map f)) = (flipAll e o A).map (·.map f) := by
  simp only [flipAll, List.map_map]; rfl

theorem fresh_flip {A : List Coloured} {n : Nat} (h : Fresh A n) (e o : Bool) :
    Fresh (flipAll e o A) n := by
  intro C hC
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hC
  exact h D hD

/-- What a move from `P` to `d` must provide. -/
def Carries (P : List Coloured) (d : Diagram) : Prop :=
  ∃ A, Sees A d ∧ ∀ e o, Coherent (flipAll e o A) ∧
    ∀ s, Signature (flipAll e o P) s ↔ Signature (flipAll e o A) s

end KnotCert
