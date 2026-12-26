import KnotCert.Reidemeister

/-! # A crossing change alters the signature by at most 2 -/

namespace KnotCert

/-- Each square can use up at most one positive direction, so there are finitely many. -/
theorem pos_le_length (A : List Coloured) : ∀ {V : Vec → Prop} {F : Form} {k : Nat}, Closed V →
    (∀ x, V x → F.val x x = goeritz A x x ∨ F.val x x = -goeritz A x x) → Pos V F k →
    k ≤ A.length := by
  induction A with
  | nil =>
    intro V F k hV h hp
    cases k with
    | zero => exact Nat.le_refl _
    | succ k =>
      obtain ⟨v, hv, hpos, _⟩ := hp
      have := h v hv
      simp only [goeritz] at this; grind
  | cons C R ih =>
    intro V F k hV h hp
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hl : Functional fun v => v C.a - v C.c := by intro v t v'; simp only [axpy]; grind
      have := ih (hV.kernel hl) (fun x hx => by
        have h1 := h x hx.1; have h2 := hx.2
        simp only [goeritz, Coloured.term, h2] at h1; grind) (Pos.kernel k hV hl hp)
      simp only [List.length_cons]; omega

theorem exists_signature_ge (A : List Coloured) {p₀ q₀ : Nat} (hp : Pos (Space A) (form A) p₀)
    (hq : Pos (Space A) (form A).neg q₀) : ∃ p q : Nat, Top (Pos (Space A) (form A)) p ∧
      Top (Pos (Space A) (form A).neg) q ∧ p₀ ≤ p ∧ q₀ ≤ q := by
  obtain ⟨p, h1, h2⟩ := exists_top (n := A.length) hp fun k hk =>
    pos_le_length A (space_closed A) (fun x _ => Or.inl rfl) hk
  obtain ⟨q, h3, h4⟩ := exists_top (n := A.length) hq fun k hk =>
    pos_le_length A (space_closed A) (fun x _ => Or.inr rfl) hk
  exact ⟨p, q, h1, h3, h2, h4⟩

/-- Swap over and under at one crossing. -/
def Coloured.switch (C : Coloured) : Coloured := { C with under := !C.under }

theorem switch_term (C : Coloured) (x : Vec) : C.switch.term x x =
    C.term x x - 2 * C.sign * ((x C.a - x C.c) * (x C.a - x C.c)) := by
  rcases C with ⟨a, b, c, d, u, w, o, p⟩
  cases w <;> cases u <;> simp [Coloured.term, Coloured.switch, Coloured.sign] <;> grind

private theorem switch_aux {V : Vec → Prop} {F F' : Form} {l : Vec → Rat} (hV : Closed V)
    (hl : Functional l) (h : ∀ x, F.val x x = F'.val x x + 2 * (l x * l x)) (k : Nat) :
    (Pos V F' k → Pos V F k) ∧ (Pos V F (k + 1) → Pos V F' k) :=
  ⟨Pos.congr hV hV fun x hx => ⟨hx, by have := h x; have := square_nonneg (l x); grind⟩,
   fun hp => Pos.congr (hV.kernel hl) hV
    (fun x hx => ⟨hx.1, by have := h x; rw [hx.2] at this; grind⟩) (Pos.kernel k hV hl hp)⟩

theorem switch_signature (C : Coloured) (R : List Coloured) {s : Int}
    (hs : Signature (C :: R) s) :
    ∃ s', Signature (C.switch :: R) s' ∧ s - 2 ≤ s' ∧ s' ≤ s + 2 := by
  obtain ⟨p, q, hp, hq, hs⟩ := hs
  have hV : ∀ x, Space (C.switch :: R) x ↔ Space (C :: R) x := fun x => by
    simp only [space_cons]; exact Iff.rfl
  have hl : Functional fun v : Vec => v C.a - v C.c := by intro v t v'; simp only [axpy]; grind
  have hc : corrOf (C.switch :: R) = corrOf (C :: R) -
      (if (C.ac == C.bd) == C.white then 0 else 2 * C.sign) := by
    simp only [corr_cons, Coloured.corr, Coloured.switch, Coloured.sign]
    cases C.ac <;> cases C.bd <;> cases C.white <;> cases C.under <;> simp <;> omega
  have hs : s + corrOf (C :: R) = p - q := hs
  -- both forms live on the same space
  have eV : Space (C.switch :: R) = Space (C :: R) := funext fun x => propext (hV x)
  suffices ∃ p' q' : Nat, Top (Pos (Space (C :: R)) (form (C.switch :: R))) p' ∧
      Top (Pos (Space (C :: R)) (form (C.switch :: R)).neg) q' ∧
      (if C.sign = 1 then p ≤ p' + 1 ∧ p' ≤ p ∧ q ≤ q' ∧ q' ≤ q + 1
        else p ≤ p' ∧ p' ≤ p + 1 ∧ q ≤ q' + 1 ∧ q' ≤ q) by
    obtain ⟨p', q', h1, h2, h3⟩ := this
    refine ⟨p' - q' - corrOf (C.switch :: R), ⟨p', q', eV ▸ h1, eV ▸ h2, ?_⟩, ?_⟩
    · show _ + corrOf (C.switch :: R) = _; omega
    · have : C.sign = 1 ∨ C.sign = -1 := by simp only [Coloured.sign]; split <;> simp
      rw [hc]
      rcases this with e | e <;> simp only [e] at h3 ⊢ <;> simp at h3 <;> split <;> omega
  have closed := space_closed (C :: R)
  have val : ∀ x, goeritz (C.switch :: R) x x = goeritz (C :: R) x x -
      2 * C.sign * ((x C.a - x C.c) * (x C.a - x C.c)) := by
    intro x
    simp only [goeritz, switch_term]; grind
  have top : ∀ p₀ q₀, Pos (Space (C :: R)) (form (C.switch :: R)) p₀ →
      Pos (Space (C :: R)) (form (C.switch :: R)).neg q₀ → _ := fun p₀ q₀ h1 h2 =>
    exists_signature_ge (C.switch :: R) (p₀ := p₀) (q₀ := q₀) (eV ▸ h1) (eV ▸ h2)
  rw [eV] at top
  by_cases e : C.sign = 1
  · simp only [e, if_true]
    have up := fun k => switch_aux (F := form (C :: R)) (F' := form (C.switch :: R)) (k := k) closed hl
      (fun x => by show goeritz _ x x = goeritz _ x x + _; rw [val, e]; grind)
    have dn := fun k => switch_aux (F := (form (C.switch :: R)).neg) (F' := (form (C :: R)).neg)
      (k := k) closed hl
      (fun x => by show -goeritz _ x x = -goeritz _ x x + _; rw [val, e]; grind)
    obtain ⟨p', q', h1, h2, h3, h4⟩ := top (p - 1) q
      (by cases p with
          | zero => trivial
          | succ p => exact (up p).2 hp.1) ((dn q).1 hq.1)
    refine ⟨p', q', h1, h2, by omega, hp.2 _ ((up p').1 h1.1), h4, ?_⟩
    cases q' with
    | zero => omega
    | succ q' => have := hq.2 _ ((dn q').2 h2.1); omega
  · have e' : C.sign = -1 := by
      revert e; simp only [Coloured.sign]; split <;> simp
    simp only [e, if_false]
    have up := fun k => switch_aux (F := form (C.switch :: R)) (F' := form (C :: R)) (k := k) closed hl
      (fun x => by show goeritz _ x x = goeritz _ x x + _; rw [val, e']; grind)
    have dn := fun k => switch_aux (F := (form (C :: R)).neg) (F' := (form (C.switch :: R)).neg)
      (k := k) closed hl
      (fun x => by show -goeritz _ x x = -goeritz _ x x + _; rw [val, e']; grind)
    obtain ⟨p', q', h1, h2, h3, h4⟩ := top p (q - 1) ((up p).1 hp.1)
      (by cases q with
          | zero => trivial
          | succ q => exact (dn q).2 hq.1)
    refine ⟨p', q', h1, h2, h3, ?_, by omega, hq.2 _ ((dn q').1 h2.1)⟩
    cases p' with
    | zero => omega
    | succ p' => have := hp.2 _ ((up p').2 h1.1); omega

end KnotCert
