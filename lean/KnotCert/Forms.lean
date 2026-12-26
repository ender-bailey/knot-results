/-!
# Positive parts of quadratic forms

Vectors are functions `Nat → Rat`. `Pos V F k` says that `V` contains `k`
pairwise orthogonal vectors on which the form `F` is positive. The largest such
`k` is the number of positive eigenvalues, and that this is well behaved is
Sylvester's law of inertia. `Pos.mono` is the version of it used here.
-/

namespace KnotCert

abbrev Vec := Nat → Rat

/-- `x + r y`. All linear structure is phrased with this one operation. -/
def axpy (x : Vec) (r : Rat) (y : Vec) : Vec := fun n => x n + r * y n

/-- A symmetric bilinear form. -/
structure Form where
  val : Vec → Vec → Rat
  lin : ∀ x r y z, val (axpy x r y) z = val x z + r * val y z
  symm : ∀ x y, val x y = val y x

theorem Form.lin' (F : Form) (x : Vec) (r : Rat) (y z : Vec) :
    F.val z (axpy x r y) = F.val z x + r * F.val z y := by
  rw [F.symm, F.lin, F.symm x, F.symm y]

theorem Form.sq (F : Form) (x : Vec) (r : Rat) (y : Vec) :
    F.val (axpy x r y) (axpy x r y) = F.val x x + 2 * r * F.val x y + r * r * F.val y y := by
  rw [F.lin, F.lin', F.lin', F.symm y x]; grind

def Closed (V : Vec → Prop) : Prop := ∀ x r y, V x → V y → V (axpy x r y)
def Linear (f : Vec → Vec) : Prop := ∀ x r y, f (axpy x r y) = axpy (f x) r (f y)
def Functional (l : Vec → Rat) : Prop := ∀ x r y, l (axpy x r y) = l x + r * l y

def Pos (V : Vec → Prop) (F : Form) : Nat → Prop
  | 0 => True
  | k + 1 => ∃ v, V v ∧ 0 < F.val v v ∧ Pos (fun w => V w ∧ F.val w v = 0) F k

theorem Closed.perp {V : Vec → Prop} (h : Closed V) (F : Form) (v : Vec) :
    Closed fun w => V w ∧ F.val w v = 0 := by
  intro x r y hx hy
  refine ⟨h _ _ _ hx.1 hy.1, ?_⟩
  rw [F.lin, hx.2, hy.2]; grind

theorem Closed.kernel {V : Vec → Prop} (h : Closed V) {l : Vec → Rat} (hl : Functional l) :
    Closed fun w => V w ∧ l w = 0 := by
  intro x r y hx hy
  refine ⟨h _ _ _ hx.1 hy.1, ?_⟩
  rw [hl, hx.2, hy.2]; grind

/-- A linear map that does not decrease the form carries positive parts along. -/
theorem Pos.mono : ∀ (k : Nat) {V V' : Vec → Prop} {F F' : Form} {f : Vec → Vec},
    Closed V → Closed V' → Linear f → (∀ x, V x → V' (f x)) →
    (∀ x, V x → F.val x x ≤ F'.val (f x) (f x)) → Pos V F k → Pos V' F' k
  | 0, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | k + 1, V, V', F, F', f, hV, hV', hf, hm, hle, ⟨v, hv, hpos, hrest⟩ => by
    have hc : 0 < F'.val (f v) (f v) := by have := hle v hv; grind
    refine ⟨f v, hm v hv, hc, ?_⟩
    refine Pos.mono k (f := fun w => axpy (f w) (-(F'.val (f w) (f v)) / F'.val (f v) (f v)) (f v))
      (hV.perp F v) (hV'.perp F' (f v)) ?_ ?_ ?_ hrest
    · intro x r y
      funext n
      simp only [hf x r y, F'.lin, axpy]
      grind
    · intro x hx
      refine ⟨hV' _ _ _ (hm x hx.1) (hm v hv), ?_⟩
      rw [F'.lin]; grind
    · intro x hx
      have h := hle _ (hV x (-(F'.val (f x) (f v)) / F'.val (f v) (f v)) v hx.1 hv)
      rw [F.sq, hx.2, hf, F'.sq] at h
      show F.val x x ≤ F'.val (axpy _ _ _) (axpy _ _ _)
      rw [F'.sq]
      generalize -(F'.val (f x) (f v)) / F'.val (f v) (f v) = t at h ⊢
      have h2 : 0 ≤ t * t * F.val v v := by
        apply Rat.mul_nonneg _ (by grind)
        rcases Rat.le_total (a := 0) (b := t) with h | h
        · exact Rat.mul_nonneg h h
        · have := Rat.mul_nonneg (a := -t) (b := -t) (by grind) (by grind); grind
      grind

theorem Linear.id : Linear fun x => x := fun _ _ _ => rfl

theorem Pos.congr {V V' : Vec → Prop} {F F' : Form} {k : Nat} (hV : Closed V) (hV' : Closed V')
    (h : ∀ x, V x → V' x ∧ F.val x x ≤ F'.val x x) (hp : Pos V F k) : Pos V' F' k :=
  Pos.mono k hV hV' Linear.id (fun x hx => (h x hx).1) (fun x hx => (h x hx).2) hp

theorem Pos.pred {V : Vec → Prop} {F : Form} {k : Nat} (hV : Closed V) :
    Pos V F (k + 1) → Pos V F k := fun ⟨v, _, _, h⟩ =>
  Pos.congr (hV.perp F v) hV (fun _ hx => ⟨hx.1, by grind⟩) h

/-- Imposing one linear condition costs at most one positive direction. -/
theorem Pos.kernel : ∀ (k : Nat) {V : Vec → Prop} {F : Form} {l : Vec → Rat},
    Closed V → Functional l → Pos V F (k + 1) → Pos (fun w => V w ∧ l w = 0) F k
  | 0, _, _, _, _, _, _ => trivial
  | k + 1, V, F, l, hV, hl, ⟨v, hv, hpos, hrest⟩ => by
    by_cases h0 : l v = 0
    · refine ⟨v, ⟨hv, h0⟩, hpos, ?_⟩
      refine Pos.congr ((hV.perp F v).kernel hl) ((hV.kernel hl).perp F v) ?_
        (Pos.kernel k (hV.perp F v) hl hrest)
      intro x hx; exact ⟨⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩, by grind⟩
    · refine Pos.mono (k + 1) (f := fun w => axpy w (-(l w) / l v) v)
        (hV.perp F v) (hV.kernel hl) ?_ ?_ ?_ hrest
      · intro x r y; funext n; simp only [hl x r y, axpy]; grind
      · intro x hx
        refine ⟨hV _ _ _ hx.1 hv, ?_⟩
        rw [hl]; grind
      · intro x hx
        rw [F.sq, hx.2]
        have : 0 ≤ (-(l x) / l v) * (-(l x) / l v) * F.val v v := by
          apply Rat.mul_nonneg _ (by grind)
          generalize -(l x) / l v = t
          rcases Rat.le_total (a := 0) (b := t) with h | h
          · exact Rat.mul_nonneg h h
          · have := Rat.mul_nonneg (a := -t) (b := -t) (by grind) (by grind); grind
        grind

end KnotCert
