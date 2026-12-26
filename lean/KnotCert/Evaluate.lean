import KnotCert.Bound

/-!
# Lower bounds for given diagrams

Listing independent directions in which the Goeritz form has the sign `e` bounds
the signature from one side. Directions of the other sign have to be bounded from
above. In an alternating diagram, one of the two colourings makes every square
count with the same sign, so there are none. Otherwise there are at most as many
as the linear conditions needed to make every square of the other sign vanish.
-/

namespace KnotCert

/-- The number on each edge. -/
def vec (v : List Int) : Vec := fun n => (v.getD n 0 : Int)

def intForm : List Coloured → List Int → List Int → Int
  | [], _, _ => 0
  | C :: R, v, w =>
    C.sign * ((v.getD C.a 0 - v.getD C.c 0) * (w.getD C.a 0 - w.getD C.c 0)) + intForm R v w

theorem goeritz_vec (A : List Coloured) (v w : List Int) :
    goeritz A (vec v) (vec w) = (intForm A v w : Int) := by
  induction A with
  | nil => rfl
  | cons C R ih =>
    simp only [goeritz, intForm, ih, Coloured.term, vec, Rat.intCast_add, Rat.intCast_mul,
      Rat.intCast_sub]

/-- Edges beside the same white face carry the same number. -/
def flatOn (v : List Int) (C : Coloured) : Bool :=
  if C.white then v.getD C.a 0 == v.getD C.b 0 && v.getD C.c 0 == v.getD C.d 0
  else v.getD C.b 0 == v.getD C.c 0 && v.getD C.d 0 == v.getD C.a 0

theorem space_vec {A : List Coloured} {v : List Int} (h : A.all (flatOn v) = true) :
    Space A (vec v) := by
  intro C hC
  have := List.all_eq_true.mp h C hC
  simp only [flatOn, Coloured.Flat, vec] at *
  split <;> simp_all

/-- The vectors are orthogonal, constant on white faces, and the form has sign `e` on them. -/
def independent (e : Int) (A : List Coloured) : List (List Int) → Bool
  | [] => true
  | v :: vs => A.all (flatOn v) && decide (0 < e * intForm A v v) &&
      vs.all (fun w => intForm A w v == 0) && independent e A vs

theorem pos_of_independent {A : List Coloured} {F : Form} {e : Int}
    (hF : ∀ v w, F.val (vec v) (vec w) = ((e * intForm A v w : Int) : Rat)) :
    ∀ (vs : List (List Int)) {V : Vec → Prop}, independent e A vs = true →
    (∀ v ∈ vs, Space A (vec v) → V (vec v)) → Pos V F vs.length
  | [], _, _, _ => trivial
  | v :: vs, V, h, hV => by
    simp only [independent, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := vs),
      beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨vec v, hV v (by simp) (space_vec h1), ?_, ?_⟩
    · rw [hF]; exact Rat.intCast_pos.mpr h2
    · refine pos_of_independent hF vs h4 fun w hw hs => ⟨hV w (by simp [hw]) hs, ?_⟩
      rw [hF, h3 w hw]; simp

/-- Every square counts with sign `e`, or vanishes once the pairs of edges in `ks`
carry equal numbers. A path from `C.a` to `C.c` through white corners and such
pairs shows that. -/
def held (e : Int) (ks : List (Nat × Nat)) (paths : List (List Nat)) (A : List Coloured) : Bool :=
  A.all fun C => C.sign == e || paths.any fun p =>
    p.head? == some C.a && p.getLast? == some C.c && isPath (corners true A ++ ks) p

theorem held_spec {e : Int} {ks : List (Nat × Nat)} {paths : List (List Nat)} {A : List Coloured}
    (h : held e ks paths A = true) {x : Vec} (hx : Space A x) (hk : ∀ k ∈ ks, x k.1 = x k.2) :
    ∀ C ∈ A, C.sign = e ∨ x C.a = x C.c := by
  intro C hC
  have hc := List.all_eq_true.mp h C hC
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at hc
  rcases hc with hc | ⟨p, _, ⟨h1, h2⟩, h3⟩
  · exact .inl hc
  · right
    cases p with
    | nil => simp at h1
    | cons z Z =>
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      refine (path_const (fun y hy => ?_) _ Z h3 _ (List.mem_of_getLast? h2)).symm
      rcases List.mem_append.mp hy with hy | hy
      · exact corners_const (w := true) (o := true) (by rw [flip_true]; exact hx) y hy
      · exact hk y hy

theorem goeritz_nonneg {e : Int} (he : e * e = 1) (x : Vec) : ∀ (R : List Coloured),
    (∀ C ∈ R, C.sign = e ∨ x C.a = x C.c) → 0 ≤ (e : Rat) * goeritz R x x
  | [], _ => by simp [goeritz]
  | C :: R, h => by
    have ih := goeritz_nonneg he x R fun D hD => h D (by simp [hD])
    have sq := square_nonneg (x C.a - x C.c)
    have he' : (e : Rat) * e = 1 := by rw [← Rat.intCast_mul, he]; rfl
    simp only [goeritz, Coloured.term]
    rcases h C (by simp) with h1 | h1
    · rw [h1]
      have : (e : Rat) * (↑e * ((x C.a - x C.c) * (x C.a - x C.c)) + goeritz R x x) =
        (e * e) * ((x C.a - x C.c) * (x C.a - x C.c)) + e * goeritz R x x := by grind
      rw [this, he']; grind
    · rw [h1]; grind

/-- If the form is not positive once `ks` holds, it has at most `ks.length` positive directions. -/
theorem pos_le_conditions {F : Form} : ∀ (ks : List (Nat × Nat)) {V : Vec → Prop} {k : Nat},
    Closed V → (∀ x, V x → (∀ p ∈ ks, x p.1 = x p.2) → F.val x x ≤ 0) → Pos V F k → k ≤ ks.length
  | [], _, 0, _, _, _ => Nat.le_refl _
  | [], _, k + 1, _, h, ⟨v, hv, h1, _⟩ => by have := h v hv (by simp); grind
  | _ :: _, _, 0, _, _, _ => Nat.zero_le _
  | p :: ks, V, k + 1, hV, h, hp => by
    have hl : Functional fun v => v p.1 - v p.2 := by intro v t v'; simp only [axpy]; grind
    have := pos_le_conditions ks (hV.kernel hl) (fun x hx hk => h x hx.1 fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · have := hx.2; grind
      · exact hk q hq) (Pos.kernel k hV hl hp)
    simp only [List.length_cons]; omega

/-- Evidence that the signature of `d`, or of its mirror image, is at least `2 * m - 1`. -/
def bounds (d : Diagram) (L : Layout) (e : Int) (vs : List (List Int)) (ks : List (Nat × Nat))
    (paths : List (List Nat)) (m : Nat) : Bool :=
  let A := paint d L.bits
  L.fits d && held e ks paths A && independent e A vs &&
    decide (2 * (m : Int) - 1 ≤ vs.length - ks.length - e * total (·.corr) A)

theorem needs_of_bounds {d : Diagram} {L : Layout} {e : Int} {vs : List (List Int)}
    {ks : List (Nat × Nat)} {paths : List (List Nat)} {m : Nat} (he : e = 1 ∨ e = -1)
    (h : bounds d L e vs ks paths m = true) {n : Nat} (hn : Unknots d n) : m ≤ n := by
  simp only [bounds, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hd : ∀ x, Space (paint d L.bits) x → (∀ p ∈ ks, x p.1 = x p.2) →
      0 ≤ (e : Rat) * goeritz (paint d L.bits) x x := fun x hx hk =>
    goeritz_nonneg (by rcases he with rfl | rfl <;> rfl) x _ (held_spec h2 hx hk)
  rcases he with rfl | rfl
  · obtain ⟨p, q, hp, hq, h5, _⟩ := exists_signature_ge (paint d L.bits)
      (pos_of_independent (F := form _) (e := 1) (fun v w => by
        show goeritz _ _ _ = _; rw [goeritz_vec, Int.one_mul]) vs h3
        fun _ _ h => h) (q₀ := 0) trivial
    have q0 := pos_le_conditions ks (space_closed _) (fun x hx hk => by
      show -goeritz _ _ _ ≤ 0; have := hd x hx hk; simp at this; grind) hq.1
    have := signature_bound h1 (s := p - q - total (·.corr) (paint d L.bits))
      ⟨p, q, hp, hq, by omega⟩ hn
    omega
  · obtain ⟨p, q, hp, hq, _, h5⟩ := exists_signature_ge (paint d L.bits) (p₀ := 0) trivial
      (pos_of_independent (F := (form _).neg) (e := -1) (fun v w => by
        show -goeritz _ _ _ = _; rw [goeritz_vec, ← Rat.intCast_neg]; congr 1; omega) vs h3
        fun _ _ h => h)
    have p0 := pos_le_conditions ks (space_closed _) (fun x hx hk => by
      show goeritz _ _ _ ≤ 0; have := hd x hx hk; simp at this; grind) hp.1
    have := signature_bound h1 (s := p - q - total (·.corr) (paint d L.bits))
      ⟨p, q, hp, hq, by omega⟩ hn
    omega

end KnotCert
