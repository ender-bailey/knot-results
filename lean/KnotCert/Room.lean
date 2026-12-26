import KnotCert.Lattice

/-!
# A finite search for vectors with given products

`run` looks for integer vectors in `ℤ^m` with given products, one coordinate at a time. If it answers `true`, there are none
(`run_sound`). A coordinate gives one number for each vector, a column. The products are listed as a triangle: row `i` holds
the products of vector `i` with the vectors `i, i + 1, ...`. The search takes a column that is not 0 for the first vector whose
square is not used up, tries all values, and takes its share off the products. By Cauchy and Schwarz most values are too large
at once. Signs and the order of the columns do not matter. `bad` forbids some columns.
-/

namespace KnotCert

/-- The products that are left after a column. -/
def shareRow (a : Int) : List Int → List Int → List Int
  | m :: r, x :: c => (m - a * x) :: shareRow a r c
  | _, _ => []

def share : List (List Int) → List Int → List (List Int)
  | r :: T, a :: c => shareRow a r (a :: c) :: share T c
  | _, _ => []

/-- Cauchy and Schwarz for one row against the squares of the others. -/
def rowFine (d : Int) : List Int → List (List Int) → Bool
  | q :: r, (n :: _) :: T => decide (q * q ≤ d * n) && rowFine d r T
  | _, _ => true

def fine : List (List Int) → Bool
  | (d :: r) :: T => rowFine d r T && fine T
  | _ => true

/-- Does `k` hold for every way to continue a column that starts with `v`? `e` is what is left of the first square. -/
def columns (e v : Int) : List Int → List (List Int) → (List Int → Bool) → Bool
  | q :: r, (n :: _) :: T, k => decide (n < 16) && [0, 1, -1, 2, -2, 3, -3].all fun w =>
      decide (n < w * w) || decide (e * (n - w * w) < (q - v * w) * (q - v * w)) || columns e v r T fun c => k (w :: c)
  | [], [], k => k []
  | _, _, _ => false

def run : Nat → Nat → (List Int → Bool) → List (List Int) → Bool
  | fuel + 1, m, bad, (d :: r) :: T =>
    if d = 0 then run fuel m (fun c => bad (0 :: c)) T
    else match m with
      | 0 => true
      | m + 1 => decide (d < 16) && [1, 2, 3].all fun v => decide (d < v * v) || columns (d - v * v) v r T fun c =>
          bad (v :: c) ||
            let T' := share ((d :: r) :: T) (v :: c)
            !fine T' || run fuel m bad T'
  | _, _, _, _ => false

/-! ## Why it is right -/

abbrev Col := Nat → Int

def tot (cs : List Col) (f : Col → Int) : Int := match cs with
  | [] => 0
  | c :: cs => f c + tot cs f

theorem tot_congr {f g : Col → Int} : ∀ {cs : List Col}, (∀ c ∈ cs, f c = g c) → tot cs f = tot cs g
  | [], _ => rfl
  | c :: cs, h => by simp only [tot]; rw [h c (by simp), tot_congr fun c hc => h c (by simp [hc])]

theorem tot_perm (f : Col → Int) {A B : List Col} (h : A.Perm B) : tot A f = tot B f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [tot, ih]
  | swap => simp only [tot]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem tot_zero : ∀ cs : List Col, tot cs (fun _ => 0) = 0
  | [] => rfl
  | _ :: cs => by rw [tot, tot_zero cs]; rfl

theorem tot_add (f g : Col → Int) : ∀ cs : List Col, tot cs (fun c => f c + g c) = tot cs f + tot cs g
  | [] => rfl
  | _ :: cs => by simp only [tot, tot_add f g cs]; omega

theorem tot_mul (r : Int) (f : Col → Int) : ∀ cs : List Col, tot cs (fun c => r * f c) = r * tot cs f
  | [] => by simp [tot]
  | _ :: cs => by simp only [tot, tot_mul r f cs, Int.mul_add]

theorem tot_nonneg {f : Col → Int} : ∀ {cs : List Col}, (∀ c ∈ cs, 0 ≤ f c) → 0 ≤ tot cs f
  | [], _ => Int.le_refl _
  | c :: cs, h => by
    have := h c (by simp); have := tot_nonneg (cs := cs) fun c hc => h c (by simp [hc]); simp only [tot]; omega

theorem tot_squares {f : Col → Int} : ∀ {cs : List Col}, tot cs (fun c => f c * f c) = 0 → ∀ c ∈ cs, f c = 0
  | [], _, _, h => by simp at h
  | c :: cs, h, x, hx => by
    simp only [tot] at h
    have h1 := sq_nonneg (f c); have h2 := tot_nonneg (cs := cs) (f := fun c => f c * f c) fun _ _ => sq_nonneg _
    rcases List.mem_cons.mp hx with rfl | hx
    · exact sq_zero (by omega)
    · exact tot_squares (by omega) x hx

theorem cauchy (f g : Col → Int) (cs : List Col) :
    tot cs (fun c => f c * g c) * tot cs (fun c => f c * g c) ≤ tot cs (fun c => f c * f c) * tot cs (fun c => g c * g c) := by
  generalize hA : tot cs (fun c => f c * f c) = A
  generalize hB : tot cs (fun c => g c * g c) = B
  generalize hC : tot cs (fun c => f c * g c) = C
  have hB0 : 0 ≤ B := by rw [← hB]; exact tot_nonneg fun _ _ => sq_nonneg _
  rcases Int.lt_or_eq_of_le hB0 with h | h
  · have h1 : 0 ≤ tot cs fun c => (B * f c - C * g c) * (B * f c - C * g c) := tot_nonneg fun _ _ => sq_nonneg _
    have h2 : (tot cs fun c => (B * f c - C * g c) * (B * f c - C * g c)) = B * (A * B - C * C) := by
      rw [tot_congr (g := fun c => (B * B) * (f c * f c) + ((-2 * B * C) * (f c * g c) + (C * C) * (g c * g c)))
        fun c _ => by grind, tot_add, tot_add, tot_mul, tot_mul, tot_mul, hA, hB, hC]
      grind
    rw [h2] at h1
    have := Int.nonneg_of_mul_nonneg_right h1 h
    omega
  · have : C = 0 := by
      rw [← hC, tot_congr (g := fun _ => 0) fun c hc => by
        rw [tot_squares (f := g) (hB.trans h.symm) c hc, Int.mul_zero], tot_zero]
    rw [this, ← h]; simp

/-- `r` lists the products of `a` with the vectors `o, o + 1, ...`. -/
def RowIs (a : Col → Int) (cs : List Col) : Nat → List Int → Prop
  | _, [] => True
  | o, m :: r => m = tot cs (fun c => a c * c o) ∧ RowIs a cs (o + 1) r

def Gram (cs : List Col) : Nat → List (List Int) → Prop
  | _, [] => True
  | o, r :: T => r.length = T.length + 1 ∧ RowIs (· o) cs o r ∧ Gram cs (o + 1) T

def seg (c : Col) : Nat → Nat → List Int
  | _, 0 => []
  | o, n + 1 => c o :: seg c (o + 1) n

theorem RowIs.perm {a : Col → Int} {A B : List Col} (h : A.Perm B) : ∀ {r : List Int} {o : Nat}, RowIs a A o r → RowIs a B o r
  | [], _, _ => trivial
  | _ :: _, _, ⟨h1, h2⟩ => ⟨by rw [h1, tot_perm _ h], h2.perm h⟩

theorem Gram.perm {A B : List Col} (h : A.Perm B) : ∀ {T : List (List Int)} {o : Nat}, Gram A o T → Gram B o T
  | [], _, _ => trivial
  | _ :: _, _, ⟨h1, h2, h3⟩ => ⟨h1, h2.perm h, h3.perm h⟩

theorem share_row {a : Col → Int} {c : Col} {cs : List Col} : ∀ {r : List Int} {o : Nat}, RowIs a (c :: cs) o r →
    RowIs a cs o (shareRow (a c) r (seg c o r.length)) ∧ (shareRow (a c) r (seg c o r.length)).length = r.length
  | [], _, _ => ⟨trivial, rfl⟩
  | m :: r, o, ⟨h1, h2⟩ => by
    have ih := share_row h2
    refine ⟨⟨by rw [h1, tot]; omega, ih.1⟩, by simp only [List.length_cons, seg, shareRow, ih.2]⟩

theorem share_length : ∀ (T : List (List Int)) (c : Col) (o : Nat), (share T (seg c o T.length)).length = T.length
  | [], _, _ => rfl
  | _ :: T, c, o => by simp only [List.length_cons, seg, share, share_length T c (o + 1)]

theorem share_gram {c : Col} {cs : List Col} : ∀ {T : List (List Int)} {o : Nat}, Gram (c :: cs) o T →
    Gram cs o (share T (seg c o T.length))
  | [], _, _ => trivial
  | r :: T, o, ⟨h1, h2, h3⟩ => by
    have h4 := share_row h2
    rw [h1] at h4
    simp only [List.length_cons, seg, share] at h4 ⊢
    exact ⟨by rw [h4.2, share_length], h4.1, share_gram h3⟩

theorem row_fine {a : Col → Int} {cs : List Col} {d : Int} (hd : d = tot cs fun c => a c * a c) :
    ∀ {r : List Int} {T : List (List Int)} {o : Nat}, RowIs a cs o r → Gram cs o T → rowFine d r T = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | _ :: _, [] :: _, _, _, _ => rfl
  | q :: r, (n :: _) :: T, o, ⟨h1, h2⟩, ⟨_, h3, h4⟩ => by
    rw [rowFine, row_fine hd h2 h4, Bool.and_true, decide_eq_true_eq, h1, h3.1, hd]
    exact cauchy _ _ _

theorem gram_fine {cs : List Col} : ∀ {T : List (List Int)} {o : Nat}, Gram cs o T → fine T = true
  | [], _, _ => rfl
  | [] :: _, _, _ => rfl
  | (d :: r) :: T, o, ⟨_, ⟨h2, h3⟩, h4⟩ => by rw [fine, row_fine h2 h3 h4, gram_fine h4]; rfl

theorem small_values {w n : Int} (h : w * w ≤ n) (hn : n < 16) : w ∈ [0, 1, -1, 2, -2, 3, -3] := by
  have h1 : w ≤ 3 := Classical.byContradiction fun hc => by
    have := Int.mul_le_mul (a := 4) (b := 4) (c := w) (d := w) (by omega) (by omega) (by omega) (by omega); omega
  have h2 : -3 ≤ w := Classical.byContradiction fun hc => by
    have := Int.mul_le_mul (a := 4) (b := 4) (c := -w) (d := -w) (by omega) (by omega) (by omega) (by omega)
    rw [Int.neg_mul_neg] at this; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

theorem columns_sound {a : Col → Int} {c : Col} {cs : List Col} {e : Int} (he : e = tot cs fun c => a c * a c) :
    ∀ {r : List Int} {T : List (List Int)} {o : Nat} {k : List Int → Bool}, r.length = T.length → RowIs a (c :: cs) o r →
    Gram (c :: cs) o T → columns e (a c) r T k = true → k (seg c o T.length) = true
  | [], [], _, _, _, _, _, h => h
  | [], _ :: _, _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | _ :: _, [] :: _, _, _, _, _, ⟨h, _⟩, _ => by simp at h
  | q :: r, (n :: r') :: T, o, k, hl, ⟨h1, h2⟩, ⟨_, ⟨h3, _⟩, h4⟩, h => by
    simp only [columns, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hn, h⟩ := h
    simp only [tot] at h1 h3
    have hs := tot_nonneg (cs := cs) (f := fun c => c o * c o) fun _ _ => sq_nonneg _
    have := List.all_eq_true.mp h (c o) (small_values (by omega) hn)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with (this | this) | this
    · omega
    · have hc := cauchy a (· o) cs
      rw [show q - a c * c o = tot cs fun c => a c * c o by omega, show n - c o * c o = tot cs fun c => c o * c o by omega, he] at this
      omega
    · exact columns_sound (o := o + 1) (k := fun l => k (c o :: l)) he (by simpa using hl) h2 h4 this

def flipCol (c : Col) : Col := fun i => -c i

theorem RowIs.flip {o₀ : Nat} {c : Col} {cs : List Col} : ∀ {r : List Int} {o : Nat}, RowIs (· o₀) (c :: cs) o r →
    RowIs (· o₀) (flipCol c :: cs) o r
  | [], _, _ => trivial
  | _ :: _, _, ⟨h1, h2⟩ => ⟨by rw [h1]; simp only [tot, flipCol, Int.neg_mul_neg], h2.flip⟩

theorem Gram.flip {c : Col} {cs : List Col} : ∀ {T : List (List Int)} {o : Nat}, Gram (c :: cs) o T → Gram (flipCol c :: cs) o T
  | [], _, _ => trivial
  | _ :: _, _, ⟨h1, h2, h3⟩ => ⟨h1, h2.flip, h3.flip⟩

theorem seg_flip (c : Col) : ∀ (n o : Nat), seg (flipCol c) o n = (seg c o n).map (- ·)
  | 0, _ => rfl
  | n + 1, o => by simp only [seg, List.map_cons, seg_flip c n]; rfl

theorem run_sound : ∀ {fuel m : Nat} {bad : List Int → Bool} {T : List (List Int)} {cs : List Col} {o : Nat},
    (∀ c, bad (c.map (- ·)) = bad c) → (∀ c ∈ cs, bad (seg c o T.length) = false) → cs.length ≤ m → Gram cs o T →
    run fuel m bad T = true → False
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [run] at h
  | _ + 1, _, _, [], _, _, _, _, _, _, h => by simp [run] at h
  | _ + 1, _, _, [] :: _, _, _, _, _, _, _, h => by simp [run] at h
  | fuel + 1, m, bad, (d :: r) :: T, cs, o, hb, hc, hm, ⟨h1, ⟨h2, h3⟩, h4⟩, h => by
    unfold run at h
    split at h
    · next h0 =>
      have z := tot_squares (f := (· o)) (h2.symm.trans h0)
      refine run_sound (bad := fun c => bad (0 :: c)) (fun c => ?_) (fun c hx => ?_) hm h4 h
      · have := hb (0 :: c); simpa using this
      · have := hc c hx; simp only [List.length_cons, seg] at this; rwa [z c hx] at this
    · next h0 =>
      have : ∃ c ∈ cs, c o ≠ 0 := Classical.byContradiction fun hn => h0 (by
        rw [h2, tot_congr (g := fun _ => 0) fun c hx => ?_, tot_zero]
        have : c o = 0 := Classical.byContradiction fun h => hn ⟨c, hx, h⟩
        simp only [this]; rfl)
      obtain ⟨c, hx, hne⟩ := this
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
      have p : (A ++ c :: B).Perm (c :: (A ++ B)) := List.perm_middle
      -- turn the sign of the column if necessary
      have : ∃ c', 0 < c' o ∧ Gram (c' :: (A ++ B)) o ((d :: r) :: T) ∧ bad (seg c' o ((d :: r) :: T).length) = false := by
        have G := Gram.perm p (o := o) (T := (d :: r) :: T) ⟨h1, ⟨h2, h3⟩, h4⟩
        rcases Int.lt_or_gt_of_ne hne with h | h
        · exact ⟨flipCol c, by simp only [flipCol]; omega, G.flip, by rw [seg_flip, hb]; exact hc c hx⟩
        · exact ⟨c, h, G, hc c hx⟩
      obtain ⟨c, hpos, G, hbad⟩ := this
      match m with
      | 0 => simp at hm
      | m + 1 =>
        have G0 := G
        obtain ⟨g1, ⟨g2, g3⟩, g4⟩ := G
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hd, h⟩ := h
        simp only [tot] at g2
        have hs := tot_nonneg (cs := A ++ B) (f := fun c => c o * c o) fun _ _ => sq_nonneg _
        have hv : c o ∈ [1, 2, 3] := by
          have := small_values (w := c o) (n := d) (by omega) hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢; omega
        have := List.all_eq_true.mp h (c o) hv
        simp only [Bool.or_eq_true, decide_eq_true_eq] at this
        rcases this with this | this
        · omega
        · have := columns_sound (a := (· o)) (cs := A ++ B) (by omega) (by simpa using g1) g3 g4 this
          have G' := share_gram G0
          simp only [List.length_cons, seg] at hbad G'
          rw [hbad, Bool.false_or, gram_fine G', Bool.not_true, Bool.false_or] at this
          refine run_sound hb (fun x hx' => ?_) (by simp at hm ⊢; omega) G' this
          have hl := share_length ((d :: r) :: T) c o
          simp only [List.length_cons, seg] at hl
          rw [hl]
          exact hc x (by simp only [List.mem_append, List.mem_cons] at hx' ⊢; rcases hx' with h | h <;> simp [h])

end KnotCert
