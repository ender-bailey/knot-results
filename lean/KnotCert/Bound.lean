import KnotCert.Down

/-!
# The signature bound

`signature_bound`: if a diagram can be undone in `n` crossing changes, then its
signature is at most `2 n` in absolute value.
-/

namespace KnotCert

/-! ## The triangle move -/

def ind (a n : Nat) : Int := if a = n then 1 else 0
theorem ind_self (n : Nat) : ind n n = 1 := by simp [ind]
theorem ind_eq {a n : Nat} (h : a = n) : ind a n = 1 := by simp [ind, h]
theorem ind_nonneg (a n : Nat) : 0 ≤ ind a n := by simp only [ind]; split <;> omega

theorem occ_cons (n : Nat) (C : Coloured) (R) :
    occ n (C :: R) = ind C.a n + ind C.b n + ind C.c n + ind C.d n + occ n R := rfl

theorem set_same : ∀ (A : List Coloured) (i : Nat) (C : Coloured), A[i]? = some C → A.set i C = A
  | [], _, _, h => by simp at h
  | D :: A, 0, C, h => by simp at h; subst h; rfl
  | D :: A, i + 1, C, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.set_cons_succ, set_same A i C h]

theorem get_lt {A : List Coloured} {i : Nat} {C : Coloured} (h : A[i]? = some C) :
    i < A.length := (List.getElem?_eq_some_iff.mp h).1

/-- The crossing `C` after the triangle has passed over it. -/
def Coloured.passed (C : Coloured) (a b : Nat) : Coloured :=
  ⟨a, b, C.a, C.b, C.under, !C.white, C.ac, C.bd⟩

theorem same3 {A B C A' B' C' : Coloured} {R : List Coloured}
    (h1 : ∀ R, Same (A :: R) (A' :: R)) (h2 : ∀ R, Same (B :: R) (B' :: R))
    (h3 : ∀ R, Same (C :: R) (C' :: R)) : Same (A :: B :: C :: R) (A' :: B' :: C' :: R) :=
  .trans (h1 _) (.cons (.trans (h2 _) (.cons (h3 _) _)) _)

theorem unturn {r : Nat} (hr : r < 4) (C : Coloured) : turns r (turns ((4 - r) % 4) C) = C := by
  rw [turns_add]
  have : r = 0 ∨ (4 - r) % 4 + r = 4 := by omega
  rcases this with rfl | h
  · rfl
  · rw [h, turns_four]

theorem unturn_under {r : Nat} (hr : r < 4) {C : Coloured} (hC : C.under = (r % 2 == 0)) :
    (turns ((4 - r) % 4) C).under = true := by
  rw [turns_under, hC]
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

/-- The edges of a triangle appear nowhere else. -/
theorem triangle_fresh {x y z a a' b b' c c' : Nat} {R : List Coloured}
    (hocc : ∀ n, ind x n + ind y n + ind a n + ind a' n + (ind y n + ind z n + ind b n + ind b' n +
      (ind z n + ind x n + ind c n + ind c' n + occ n R)) ≤ 2) :
    (∀ n, (n = x ∨ n = y ∨ n = z) → occ n R ≤ 0 ∧ ∀ m ∈ [a, a', b, b', c, c'], m ≠ n) ∧
    x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  have nn := ind_nonneg
  have key : ∀ n, (n = x ∨ n = y ∨ n = z) → occ n R ≤ 0 ∧
      ∀ m ∈ [a, a', b, b', c, c'], m ≠ n := by
    intro n hn
    have h1 := hocc n
    have h0 := occ_nonneg n R
    have q1 := nn x n; have q2 := nn y n; have q3 := nn z n; have q4 := nn a n
    have q5 := nn a' n; have q6 := nn b n; have q7 := nn b' n; have q8 := nn c n
    have q9 := nn c' n
    have hs := ind_self n
    refine ⟨by rcases hn with rfl | rfl | rfl <;> omega, ?_⟩
    intro m hm e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    have two : 2 ≤ ind x n + ind y n + ind z n + ind x n + ind y n + ind z n := by
      rcases hn with e | e | e <;> have := ind_eq e.symm <;> omega
    rcases hm with e' | e' | e' | e' | e' | e' <;> have := ind_eq (e'.symm.trans e) <;> omega
  have n12 : x ≠ y := by
    intro e; have h1 := hocc x; have h0 := occ_nonneg x R; have hs := ind_self x
    have q3 := nn z x; have q4 := nn a x
    have q5 := nn a' x; have q6 := nn b x; have q7 := nn b' x; have q8 := nn c x
    have q9 := nn c' x
    rw [← e] at h1; omega
  have n23 : y ≠ z := by
    intro e; have h1 := hocc y; have h0 := occ_nonneg y R; have hs := ind_self y
    have q3 := nn x y; have q4 := nn a y
    have q5 := nn a' y; have q6 := nn b y; have q7 := nn b' y; have q8 := nn c y
    have q9 := nn c' y
    rw [← e] at h1; omega
  have n13 : x ≠ z := by
    intro e; have h1 := hocc x; have h0 := occ_nonneg x R; have hs := ind_self x
    have q3 := nn y x; have q4 := nn a x
    have q5 := nn a' x; have q6 := nn b x; have q7 := nn b' x; have q8 := nn c x
    have q9 := nn c' x
    rw [← e] at h1; omega
  exact ⟨key, n12, n23, n13⟩

theorem triangle_flipped {R : List Coloured} {A B C : Coloured} {x y z a a' b b' c c' : Nat}
    (hA : A.lab = (x, y, a, a')) (hB : B.lab = (y, z, b, b')) (hC : C.lab = (z, x, c, c'))
    (hocc : ∀ n, occ n (A :: B :: C :: R) ≤ 2) (hu : Mixed A.under B.under C.under)
    (h : Coherent (A :: B :: C :: R)) :
    Coherent (A.passed c' b :: B.passed a' c :: C.passed b' a :: R) ∧
    ∀ s, Signature (A :: B :: C :: R) s ↔
      Signature (A.passed c' b :: B.passed a' c :: C.passed b' a :: R) s := by
  rcases A with ⟨a1, a2, a3, a4, u₁, w, o, p⟩
  rcases B with ⟨b1, b2, b3, b4, u₂, w₂, p₂, r⟩
  rcases C with ⟨c1, c2, c3, c4, u₃, w₃, r₃, o₃⟩
  simp only [Coloured.lab, Prod.mk.injEq] at hA hB hC
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hA
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hB
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hC
  simp only [occ_cons] at hocc
  obtain ⟨key, n12, n23, n13⟩ := triangle_fresh hocc
  have hx := key c2 (by simp); have hy := key b1 (by simp); have hz := key c1 (by simp)
  have fx := fresh_of_occ hx.1; have fy := fresh_of_occ hy.1; have fz := fresh_of_occ hz.1
  have sums : ∀ g : Nat → Int,
      sg w * (g c2 - g b1 + g a3 - g a4) + (sg w₂ * (g b1 - g c1 + g b3 - g b4) +
        (sg w₃ * (g c1 - g c2 + g c3 - g c4) + sidesOf R g)) = 0 ∧
      sg o * (g c2 - g a3) + sg p * (g b1 - g a4) + (sg p₂ * (g b1 - g b3) +
        sg r * (g c1 - g b4) + (sg r₃ * (g c1 - g c3) + sg o₃ * (g c2 - g c4) + flowOf R g)) = 0 :=
    fun g => h g
  have vx : at_ c2 c2 = 1 ∧ at_ c2 b1 = 0 ∧ at_ c2 c1 = 0 := by simp [at_, n12.symm, n13.symm]
  have vy : at_ b1 c2 = 0 ∧ at_ b1 b1 = 1 ∧ at_ b1 c1 = 0 := by simp [at_, n12, n23.symm]
  have vz : at_ c1 c2 = 0 ∧ at_ c1 b1 = 0 ∧ at_ c1 c1 = 1 := by simp [at_, n13, n23]
  have out : ∀ n, (∀ m ∈ [a3, a4, b3, b4, c3, c4], m ≠ n) → at_ n a3 = 0 ∧ at_ n a4 = 0 ∧
      at_ n b3 = 0 ∧ at_ n b4 = 0 ∧ at_ n c3 = 0 ∧ at_ n c4 = 0 := by
    intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hn; simp [at_, hn]
  have sx := sums (at_ c2); have sy := sums (at_ b1)
  have sz := sums (at_ c1)
  simp only [vx, out c2 hx.2, sides_at fx, flow_at fx] at sx
  simp only [vy, out b1 hy.2, sides_at fy, flow_at fy] at sy
  simp only [vz, out c1 hz.2, sides_at fz, flow_at fz] at sz
  have e1 : w₃ = w := sg_inj (by omega)
  have e2 : w₂ = w := sg_inj (by omega)
  have e3 : o₃ = !o := sg_neg (by omega)
  have e4 : p₂ = !p := sg_neg (by omega)
  have e5 : r₃ = !r := sg_neg (by omega)
  subst e1 e2 e3 e4 e5
  refine ⟨triangle_coherent (x := c2) (y := b1) (z := c1) h, fun s => ?_⟩
  exact triangle fx fy fz n12 n23 n13
    (fun n hn => ⟨hx.2 n hn, hy.2 n hn, hz.2 n hn⟩) hu s

theorem passed_flip (C : Coloured) (a b : Nat) (e o : Bool) :
    (C.passed a b).flip e o = (C.flip e o).passed a b := by
  rcases C with ⟨_, _, _, _, u, w, q, p⟩
  cases w <;> cases e <;> rfl

/-- The triangle move on coloured diagrams, up to turning crossings. -/
theorem triangle_parts {P : List Coloured} {d e : Diagram} {i r j s k t : Nat} (hP : Fits P d)
    (h : applyMove d (.r3 i r j s k t) = some e) :
    ∃ (Q R : List Coloured) (A B C : Coloured) (x y z a a' b b' c c' : Nat),
      Same P (A :: B :: C :: R) ∧
      Same Q (A.passed c' b :: B.passed a' c :: C.passed b' a :: R) ∧ Plain Q e ∧
      A.lab = (x, y, a, a') ∧ B.lab = (y, z, b, b') ∧ C.lab = (z, x, c, c') ∧
      (∀ n, occ n (A :: B :: C :: R) ≤ 2) ∧ Mixed A.under B.under C.under := by
  obtain ⟨c₁, c₂, c₃, x, y, z, a, a', b, b', c, c', h1, h2, h3, e1, e2, e3, hr, hs, ht,
    hij, hjk, hik, hmix, rfl⟩ := inv_r3 h
  obtain ⟨A, hA, lA, uA⟩ := plain_get hP.plain h1
  obtain ⟨B, hB, lB, uB⟩ := plain_get hP.plain h2
  obtain ⟨C, hC, lC, uC⟩ := plain_get hP.plain h3
  obtain ⟨R, hR⟩ := set3 P i j k (get_lt hA) (get_lt hB) (get_lt hC) hij hjk hik
  have perm : P.Perm (A :: B :: C :: R) := by
    have := hR A B C; rwa [set_same P i A hA, set_same P j B hB, set_same P k C hC] at this
  have same : Same P (turns r A :: turns s B :: turns t C :: R) := .trans (.perm perm)
    (same3 (same_turns r A) (same_turns s B) (same_turns t C))
  have hocc : ∀ n, occ n (turns r A :: turns s B :: turns t C :: R) ≤ 2 := by
    intro n
    have a1 : occ n (turns r A :: turns s B :: turns t C :: R) = occ n (A :: B :: C :: R) := by
      have g : ∀ m D S, occ n (turns m D :: S) = occ n (D :: S) := fun m D S => occ_turns n m D S
      have g' : ∀ D S, occ n (D :: S) = ind D.a n + ind D.b n + ind D.c n + ind D.d n + occ n S :=
        fun _ _ => rfl
      rw [g, g' A, g, g' B, g, ← g' B, ← g' A]
    rw [a1, ← occ_perm perm]; exact hP.twice n
  have lA' : (turns r A).lab = (x, y, a, a') := by rw [turns_lab, lA, e1]
  have lB' : (turns s B).lab = (y, z, b, b') := by rw [turns_lab, lB, e2]
  have lC' : (turns t C).lab = (z, x, c, c') := by rw [turns_lab, lC, e3]
  have uA' : (turns r A).under = (r % 2 == 0) := by rw [turns_under, uA]; simp
  have uB' : (turns s B).under = (s % 2 == 0) := by rw [turns_under, uB]; simp
  have uC' : (turns t C).under = (t % 2 == 0) := by rw [turns_under, uC]; simp
  let X := (turns r A).passed c' b
  let Y := (turns s B).passed a' c
  let Z := (turns t C).passed b' a
  have lX : X.lab = (c', b, x, y) := by
    obtain ⟨p1, p2, _, _⟩ := lab_eq lA'; simp only [X, Coloured.passed, Coloured.lab, p1, p2]
  have lY : Y.lab = (a', c, y, z) := by
    obtain ⟨p1, p2, _, _⟩ := lab_eq lB'; simp only [Y, Coloured.passed, Coloured.lab, p1, p2]
  have lZ : Z.lab = (b', a, z, x) := by
    obtain ⟨p1, p2, _, _⟩ := lab_eq lC'; simp only [Z, Coloured.passed, Coloured.lab, p1, p2]
  let Q := ((P.set i (turns ((4 - r) % 4) X)).set j (turns ((4 - s) % 4) Y)).set k
    (turns ((4 - t) % 4) Z)
  have hQ : Plain Q (((d.set i (rot (c', b, x, y) ((4 - r) % 4))).set j
      (rot (a', c, y, z) ((4 - s) % 4))).set k (rot (b', a, z, x) ((4 - t) % 4))) :=
    set_plain (set_plain (set_plain hP.plain i (by rw [turns_lab, lX]) (unturn_under (C := X) hr uA'))
      j (by rw [turns_lab, lY]) (unturn_under (C := Y) hs uB')) k (by rw [turns_lab, lZ])
      (unturn_under (C := Z) ht uC')
  have sameQ : Same Q (X :: Y :: Z :: R) := by
    refine .trans (.perm (hR _ _ _)) (same3 ?_ ?_ ?_) <;> intro S
    · have := same_turns r (turns ((4 - r) % 4) X) S; rwa [unturn hr] at this
    · have := same_turns s (turns ((4 - s) % 4) Y) S; rwa [unturn hs] at this
    · have := same_turns t (turns ((4 - t) % 4) Z) S; rwa [unturn ht] at this
  have hm : Mixed (turns r A).under (turns s B).under (turns t C).under := by
    rw [uA', uB', uC']; intro hh; apply hmix
    rcases Nat.mod_two_eq_zero_or_one r with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one s with h' | h' <;>
      rcases Nat.mod_two_eq_zero_or_one t with h'' | h'' <;> simp [h, h', h''] at hh ⊢
  exact ⟨Q, R, turns r A, turns s B, turns t C, x, y, z, a, a', b, b', c, c', same, sameQ, hQ,
    lA', lB', lC', hocc, hm⟩

theorem carries_triangle {P : List Coloured} {d e : Diagram} {i r j s k t : Nat} (hP : Fits P d)
    (h : applyMove d (.r3 i r j s k t) = some e) : Carries P e := by
  obtain ⟨Q, R, A, B, C, x, y, z, a, a', b, b', c, c', same, sameQ, hQ, lA', lB', lC', hocc, hm⟩ :=
    triangle_parts hP h
  refine ⟨Q, ⟨Q, .refl _, hQ⟩, fun ε o => ?_⟩
  have f1 : Same (flipAll ε o P) (A.flip ε o :: B.flip ε o ::
    C.flip ε o :: flipAll ε o R) := same.flip ε o
  have f2 : Same (flipAll ε o Q) ((A.passed c' b).flip ε o :: (B.passed a' c).flip ε o :: (C.passed b' a).flip ε o :: flipAll ε o R) :=
    sameQ.flip ε o
  have foc : ∀ n, occ n (A.flip ε o :: B.flip ε o ::
      C.flip ε o :: flipAll ε o R) ≤ 2 := by
    intro n
    have e : ∀ S : List Coloured, occ n (flipAll ε o S) = occ n S := by
      intro S; induction S with
      | nil => rfl
      | cons D S ih =>
        have : flipAll ε o (D :: S) = D.flip ε o :: flipAll ε o S := rfl
        rw [this, occ_cons, occ_cons, ih]; rfl
    have := hocc n
    rw [← e] at this; exact this
  have key := triangle_flipped (A := A.flip ε o) (B := B.flip ε o)
    (C := C.flip ε o) (R := flipAll ε o R) lA' lB' lC' foc hm
    (f1.coherent.mp (flip_coherent hP.coherent ε o))
  rw [← passed_flip, ← passed_flip, ← passed_flip] at key
  exact ⟨f2.coherent.mpr key.1, fun s => f1.signature.trans ((key.2 s).trans f2.signature.symm)⟩

theorem carries {L : Layout} {path : List Nat} {d e : Diagram} {m : Move}
    (hL : L.fits d = true) (hk : keepsTogether d L path m = true) (h : applyMove d m = some e) :
    Carries (paint d L.bits) e := by
  have hP := fits_spec hL
  cases m with
  | r1 i r => exact carries_kink hP h
  | r2 i r j s => exact carries_bigon hP hk h
  | r3 i r j s k t => exact carries_triangle hP h

/-! ## Equivalent diagrams have the same signatures -/

/-- Every coloured version of `d` has a partner over `e` with the same signature. -/
def Moves (d e : Diagram) : Prop :=
  ∀ A, Sees A d → Coherent A → ∃ B, Sees B e ∧ Coherent B ∧ ∀ s, Signature A s ↔ Signature B s

theorem moves_step {d e : Diagram} {m : Move} {L L' : Layout} {path : List Nat}
    (hd : L.fits d = true) (he : L'.fits e = true) (hk : keepsTogether d L path m = true)
    (h : applyMove d m = some e) : Moves d e ∧ Moves e d := by
  obtain ⟨Q, hQ, hc⟩ := carries hd hk h
  have hP := fits_spec hd
  have hP' := fits_spec he
  constructor
  · intro A hA hcA
    obtain ⟨ε, o, hs⟩ := canonical hP hA hcA
    exact ⟨_, hQ.flip ε o, (hc ε o).1, fun s => hs.signature.trans ((hc ε o).2 s)⟩
  · intro A hA hcA
    obtain ⟨ε, o, hs⟩ := canonical hP' hA hcA
    have hcQ : Coherent Q := by have := (hc true true).1; rwa [flip_true] at this
    obtain ⟨ε₀, o₀, hs₀⟩ := canonical hP' hQ hcQ
    have h1 := hs₀.flip (ε₀ == ε) (o₀ == o)
    have e1 : (flipAll ε₀ o₀ (paint e L'.bits)).map (·.flip (ε₀ == ε) (o₀ == o)) =
        flipAll ε o (paint e L'.bits) := by
      have := flip_flip ε₀ o₀ (ε₀ == ε) (o₀ == o) (paint e L'.bits)
      rw [show (ε₀ == (ε₀ == ε)) = ε by cases ε₀ <;> cases ε <;> rfl,
        show (o₀ == (o₀ == o)) = o by cases o₀ <;> cases o <;> rfl] at this
      exact this
    rw [e1] at h1
    exact ⟨_, ⟨_, .refl _, hP.plain.flip _ _⟩, flip_coherent hP.coherent _ _, fun s =>
      hs.signature.trans (h1.signature.symm.trans ((hc (ε₀ == ε) (o₀ == o)).2 s).symm)⟩

/-! ## Relabelling -/

theorem lift_perm {l m : Diagram} (h : l.Perm m) :
    ∀ {A : List Coloured}, Plain A l → ∃ B, A.Perm B ∧ Plain B m := by
  induction h with
  | nil => intro A hA; exact ⟨A, .refl _, hA⟩
  | cons x _ ih =>
    intro A hA
    cases A with
    | nil => have := hA.1; simp at this
    | cons C A =>
      have h1 := hA.1; simp only [List.map_cons, List.cons.injEq] at h1
      obtain ⟨B, p, q⟩ := ih (A := A) ⟨h1.2, fun C hC => hA.2 C (by simp [hC])⟩
      exact ⟨C :: B, p.cons C, by rw [List.map_cons, q.1, h1.1], by
        intro D hD; rcases List.mem_cons.mp hD with rfl | hD
        · exact hA.2 _ (by simp)
        · exact q.2 D hD⟩
  | swap x y l =>
    intro A hA
    match A, hA with
    | [], hA => have := hA.1; simp at this
    | [_], hA => have := hA.1; simp at this
    | C :: D :: A, hA =>
      have h1 := hA.1; simp only [List.map_cons, List.cons.injEq] at h1
      refine ⟨D :: C :: A, .swap _ _ _, by simp only [List.map_cons, h1.1, h1.2.1, h1.2.2], ?_⟩
      intro E hE; exact hA.2 E (by simp only [List.mem_cons] at *; grind)
  | trans _ _ h1 h2 =>
    intro A hA
    obtain ⟨B, p, q⟩ := h1 hA
    obtain ⟨C, p', q'⟩ := h2 q
    exact ⟨C, p.trans p', q'⟩

/-- Half turns do not matter. -/
theorem half_turn_list {w : List (Nat × Nat)} (f : Nat → Crossing)
    (hw : ∀ x ∈ w, x.2 = 0 ∨ x.2 = 2) :
    (∀ A, Plain A (w.map fun x => f x.1) → ∃ B, Same A B ∧ Plain B (w.map fun x => rot (f x.1) x.2)) ∧
    (∀ A, Plain A (w.map fun x => rot (f x.1) x.2) → ∃ B, Same A B ∧ Plain B (w.map fun x => f x.1)) := by
  induction w with
  | nil => exact ⟨fun A hA => ⟨A, .refl _, hA⟩, fun A hA => ⟨A, .refl _, hA⟩⟩
  | cons x w ih =>
    have ih := ih fun y hy => hw y (by simp [hy])
    have hx := hw x (by simp)
    have back : rot (rot (f x.1) x.2) x.2 = f x.1 := by
      obtain ⟨a, b, c, d⟩ := f x.1
      rcases hx with h | h <;> rw [h] <;> rfl
    have step : ∀ (c : Crossing) (l l' : Diagram),
        (∀ A, Plain A l → ∃ B, Same A B ∧ Plain B l') →
        ∀ A, Plain A (c :: l) → ∃ B, Same A B ∧ Plain B (rot c x.2 :: l') := by
      intro c l l' hl A hA
      cases A with
      | nil => have := hA.1; simp at this
      | cons C A =>
        have h1 := hA.1; simp only [List.map_cons, List.cons.injEq] at h1
        obtain ⟨B, p, q⟩ := hl A ⟨h1.2, fun D hD => hA.2 D (by simp [hD])⟩
        refine ⟨turns x.2 C :: B, .trans (same_turns x.2 C A) (p.cons _),
          by rw [List.map_cons, q.1, turns_lab, h1.1], ?_⟩
        intro D hD
        rcases List.mem_cons.mp hD with rfl | hD
        · rw [turns_under, hA.2 C (by simp)]; rcases hx with h | h <;> rw [h] <;> rfl
        · exact q.2 D hD
    constructor
    · exact step _ _ _ ih.1
    · intro A hA
      obtain ⟨B, p, q⟩ := step _ _ _ ih.2 A hA
      exact ⟨B, p, by simp only [List.map_cons]; rw [back] at q; exact q⟩

def mapLabels (f : Nat → Nat) (d : Diagram) : Diagram :=
  d.map fun (a, b, c, e) => (f a, f b, f c, f e)

theorem zip_swapped : ∀ (l m : List Nat), ∀ p ∈ l.zip m, (p.2, p.1) ∈ m.zip l
  | [], _, p, h => by simp at h
  | _ :: _, [], p, h => by simp at h
  | a :: l, b :: m, p, h => by
    rw [List.zip_cons_cons] at h ⊢
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (zip_swapped l m p h)

theorem modify_get {α : Type} : ∀ (d : List α) (i : Nat) (f : α → α) (c : α), d[i]? = some c →
    d.modify i f = d.set i (f c)
  | [], _, _, _, h => by simp at h
  | a :: d, 0, f, c, h => by simp at h; subst h; rfl
  | a :: d, i + 1, f, c, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.modify_succ_cons, List.set_cons_succ, modify_get d i f c h]

theorem labels_cons (a b c e : Nat) (d : Diagram) :
    labels ((a, b, c, e) :: d) = a :: b :: c :: e :: labels d := rfl

theorem exists_relabel : ∀ (d e : Diagram), d.length = e.length →
    (∀ p ∈ (labels d).zip (labels e), ∀ q ∈ (labels d).zip (labels e),
      p.1 = q.1 → p.2 = q.2) → ∃ f, e = mapLabels f d := by
  intro d e hl h
  let ps := (labels d).zip (labels e)
  let f : Nat → Nat := fun n => ((ps.find? (·.1 == n)).map (·.2)).getD 0
  have hf : ∀ p ∈ ps, f p.1 = p.2 := by
    intro p hp
    cases hq : ps.find? (·.1 == p.1) with
    | none => have := List.find?_eq_none.mp hq p hp; simp at this
    | some q =>
      have h1 := List.mem_of_find?_eq_some hq
      have h2 : q.1 = p.1 := by have := List.find?_some hq; simpa using this
      show ((ps.find? (·.1 == p.1)).map (·.2)).getD 0 = p.2
      rw [hq]; exact h q h1 p hp h2
  refine ⟨f, ?_⟩
  have : ∀ (d e : Diagram), d.length = e.length →
      (∀ p ∈ (labels d).zip (labels e), f p.1 = p.2) → e = mapLabels f d := by
    intro d
    induction d with
    | nil => intro e hl _; cases e with | nil => rfl | cons _ _ => simp at hl
    | cons c d ih =>
      intro e hl hp
      cases e with
      | nil => simp at hl
      | cons c' e =>
        obtain ⟨a, b, x, y⟩ := c
        obtain ⟨a', b', x', y'⟩ := c'
        simp only [labels_cons, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hp
        have := ih e (by simpa using hl) hp.2.2.2.2
        simp only [mapLabels, List.map_cons] at this ⊢
        rw [← this, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1]
  exact this d e hl hf

theorem map_signature {A : List Coloured} {f g : Nat → Nat}
    (h : ∀ C ∈ A, g (f C.a) = C.a ∧ g (f C.b) = C.b ∧ g (f C.c) = C.c ∧ g (f C.d) = C.d) (s : Int) :
    Signature A s ↔ Signature (A.map (·.map f)) s := by
  have ag : ∀ v : Vec, Agree A (fun n => v (g (f n))) v := fun v C hC => by
    obtain ⟨h1, h2, h3, h4⟩ := h C hC; simp [h1, h2, h3, h4]
  refine signature_of_exceeds (a := 0) (b := 0) (exceeds_same (f := fun v n => v (g n))
    (g := fun v n => v (f n)) (space_closed _) (space_closed _) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) ?_ ?_) (by rw [corr_map]; omega)
  · intro v hv
    exact ⟨(space_map f A _).mpr ((space_agree (ag v)).mpr hv), by
      show goeritz _ _ _ = goeritz _ _ _
      rw [goeritz_map]; exact goeritz_agree (ag v) (ag v)⟩
  · intro v hv
    exact ⟨(space_map f A v).mp hv, (goeritz_map f A v v).symm⟩

theorem mem_labels {A : List Coloured} {d : Diagram} (h : Plain A d) {C : Coloured} (hC : C ∈ A) :
    C.a ∈ labels d ∧ C.b ∈ labels d ∧ C.c ∈ labels d ∧ C.d ∈ labels d := by
  have : C.lab ∈ d := by rw [← h.1]; exact List.mem_map_of_mem hC
  simp only [labels, List.mem_flatMap]
  exact ⟨⟨_, this, by simp [Coloured.lab]⟩, ⟨_, this, by simp [Coloured.lab]⟩,
    ⟨_, this, by simp [Coloured.lab]⟩, ⟨_, this, by simp [Coloured.lab]⟩⟩

theorem labels_map (f : Nat → Nat) (d : Diagram) : labels (mapLabels f d) = (labels d).map f := by
  induction d with
  | nil => rfl
  | cons c d ih =>
    obtain ⟨a, b, x, y⟩ := c
    have : mapLabels f ((a, b, x, y) :: d) = (f a, f b, f x, f y) :: mapLabels f d := rfl
    rw [this, labels_cons, labels_cons, ih]; rfl

theorem moves_map {d : Diagram} {f g : Nat → Nat} (h : ∀ n ∈ labels d, g (f n) = n) :
    Moves d (mapLabels f d) := by
  intro A ⟨B, hs, hB⟩ hc
  refine ⟨B.map (·.map f), ⟨_, .refl _, map_plain hB f⟩, ?_, fun s => ?_⟩
  · refine coherent_map fun k => (hs.coherent.mp hc) _
  · refine hs.signature.trans (map_signature (g := g) (fun C hC => ?_) s)
    obtain ⟨h1, h2, h3, h4⟩ := mem_labels hB hC
    exact ⟨h _ h1, h _ h2, h _ h3, h _ h4⟩

theorem moves_of_sees {d e : Diagram} (h : ∀ A, Plain A d → ∃ B, Same A B ∧ Plain B e) :
    Moves d e := fun _ ⟨B, hs, hB⟩ hc =>
  let ⟨C, h1, h2⟩ := h B hB
  ⟨C, ⟨C, .refl _, h2⟩, (Same.trans hs h1).coherent.mp hc, fun _ => (Same.trans hs h1).signature⟩

theorem Moves.trans {d e f : Diagram} (h : Moves d e) (h' : Moves e f) : Moves d f :=
  fun A hA hc =>
    let ⟨B, hB, hcB, h1⟩ := h A hA hc
    let ⟨C, hC, hcC, h2⟩ := h' B hB hcB
    ⟨C, hC, hcC, fun s => (h1 s).trans (h2 s)⟩

theorem range_getD (d : Diagram) (z : Crossing) :
    (List.range d.length).map (fun i => d.getD i z) = d := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- What `sameDiagram` checks: reorder, take half turns, then rename the edges one to one. -/
theorem relabel_parts {d e : Diagram} {w : List (Nat × Nat)} (h : sameDiagram d e w = true) :
    ∃ (f : Nat → Crossing) (k g : Nat → Nat), (w.map fun x => f x.1).Perm d ∧
      (∀ x ∈ w, x.2 = 0 ∨ x.2 = 2) ∧ e = mapLabels k (w.map fun x => rot (f x.1) x.2) ∧
      (w.map fun x => rot (f x.1) x.2) = mapLabels g e ∧
      (∀ n ∈ labels (w.map fun x => rot (f x.1) x.2), g (k n) = n) ∧
      ∀ n ∈ labels e, k (g n) = n := by
  simp only [sameDiagram, Bool.and_eq_true, beq_iff_eq, List.isPerm_iff, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨hl, hl'⟩, hperm⟩, hhalf⟩, hpairs⟩ := h
  let f : Nat → Crossing := fun i => d.getD i (0, 0, 0, 0)
  let d₂ := w.map fun x => rot (f x.1) x.2
  have p1 : (w.map fun x => f x.1).Perm d := by
    have := hperm.map f
    rw [List.map_map, range_getD] at this; exact this
  have e2 : (w.map fun (i, r) => rot (d.getD i (0, 0, 0, 0)) r) = d₂ := rfl
  rw [e2] at hpairs
  have hlen : d₂.length = e.length := by simp only [d₂, List.length_map]; omega
  have iff : ∀ p ∈ (labels d₂).zip (labels e), ∀ q ∈ (labels d₂).zip (labels e),
      (p.1 = q.1 ↔ p.2 = q.2) := by
    intro p hp q hq
    have := hpairs p hp q hq
    constructor <;> intro h <;> simp_all
  obtain ⟨k, hk⟩ := exists_relabel d₂ e hlen fun p hp q hq => (iff p hp q hq).mp
  obtain ⟨g, hg⟩ := exists_relabel e d₂ hlen.symm (by
    intro p hp q hq he
    have sw : ∀ p ∈ (labels e).zip (labels d₂), (p.2, p.1) ∈ (labels d₂).zip (labels e) := by
      intro p hp
      exact zip_swapped _ _ p hp
    exact (iff _ (sw p hp) _ (sw q hq)).mpr he)
  have inv : ∀ (d e : Diagram) (k g : Nat → Nat), e = mapLabels k d → d = mapLabels g e →
      ∀ n ∈ labels d, g (k n) = n := by
    intro d e k g h1 h2 n hn
    have : (labels d).map (fun n => g (k n)) = (labels d).map id := by
      have := congrArg labels h2
      rw [h1, labels_map, labels_map, List.map_map] at this
      rw [List.map_id]; exact this.symm
    exact List.map_inj_left.mp this n hn
  exact ⟨f, k, g, p1, hhalf, hk, hg, inv d₂ e k g hk hg, inv e d₂ g k hg hk⟩

theorem moves_relabel {d e : Diagram} {w : List (Nat × Nat)} (h : sameDiagram d e w = true) :
    Moves d e ∧ Moves e d := by
  obtain ⟨f, k, g, p1, hhalf, hk, hg, h1, h2⟩ := relabel_parts h
  have half := half_turn_list f (w := w) hhalf
  have m1 : Moves d (w.map fun x => f x.1) := moves_of_sees fun A hA =>
    let ⟨B, h1, h2⟩ := lift_perm (A := A) p1.symm hA; ⟨B, .perm h1, h2⟩
  have m1' : Moves (w.map fun x => f x.1) d := moves_of_sees fun A hA =>
    let ⟨B, h1, h2⟩ := lift_perm (A := A) p1 hA; ⟨B, .perm h1, h2⟩
  have m3 := moves_map h1
  have m3' := moves_map h2
  rw [← hk] at m3
  rw [← hg] at m3'
  exact ⟨m1.trans ((moves_of_sees half.1).trans m3), m3'.trans ((moves_of_sees half.2).trans m1')⟩

theorem moves_equivalent {d e : Diagram} (h : Equivalent d e) : Moves d e ∧ Moves e d := by
  induction h with
  | refl d => exact ⟨fun A hA hc => ⟨A, hA, hc, fun _ => .rfl⟩, fun A hA hc => ⟨A, hA, hc, fun _ => .rfl⟩⟩
  | move m L L' path hd he hk h => exact moves_step hd he hk h
  | relabel w h => exact moves_relabel h
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ h1 h2 => exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-! ## Crossing changes, and the bound -/

theorem change_carries {d : Diagram} (i : Nat) {A : List Coloured} (hA : Sees A d)
    (hc : Coherent A) {s : Int} (hs : Signature A s) :
    ∃ B s', Sees B (change d i) ∧ Coherent B ∧ Signature B s' ∧ s - 2 ≤ s' ∧ s' ≤ s + 2 := by
  obtain ⟨B, h1, h2⟩ := hA
  have hcB := h1.coherent.mp hc
  have hsB := h1.signature.mp hs
  cases hi : d[i]? with
  | none =>
    have : change d i = d := by
      simp only [change]; exact List.modify_eq_self (by
        have := List.getElem?_eq_none_iff.mp hi; omega)
    rw [this]; exact ⟨B, s, ⟨B, .refl _, h2⟩, hcB, hsB, by omega, by omega⟩
  | some c =>
    obtain ⟨C, hC, hl, hu⟩ := plain_get h2 hi
    obtain ⟨R, hR⟩ := set1 B i (get_lt hC)
    have p1 : B.Perm (C :: R) := by have := hR C; rwa [set_same B i C hC] at this
    obtain ⟨s', h3, h4, h5⟩ := switch_signature C R ((Same.perm p1).signature.mp hsB)
    have hsame : Same (C.switch :: R) (B.set i C.switch.turn) :=
      .trans (.turn _ _) (.perm (hR _).symm)
    refine ⟨B.set i C.switch.turn, s', ⟨_, .refl _, ?_⟩, ?_, hsame.signature.mp h3, h4, h5⟩
    · have e : change d i = d.set i (rot c 1) := by
        exact modify_get d i _ c hi
      rw [e]
      refine set_plain h2 i ?_ ?_
      · rw [← hl]; rfl
      · simp only [Coloured.turn, Coloured.switch, hu]; rfl
    · exact hsame.coherent.mp ((Same.perm p1).coherent.mp hcB)

theorem bound {d : Diagram} {n : Nat} (h : Unknots d n) : ∀ A, Sees A d → Coherent A →
    ∀ s, Signature A s → -(2 * n) ≤ s ∧ s ≤ 2 * n := by
  induction h with
  | round n =>
    intro A ⟨B, h1, h2⟩ _ s hs
    have : B = [] := by have := h2.1; simpa using this
    subst this
    obtain ⟨p, q, hp, hq, e⟩ := h1.signature.mp hs
    have z1 := pos_le_length [] (space_closed []) (fun x _ => Or.inl rfl) hp.1
    have z2 := pos_le_length [] (space_closed []) (fun x _ => Or.inr rfl) hq.1
    simp only [total, List.length_nil] at *; omega
  | equivalent he _ ih =>
    intro A hA hc s hs
    obtain ⟨B, h1, h2, h3⟩ := (moves_equivalent he).1 A hA hc
    exact ih B h1 h2 s ((h3 s).mp hs)
  | change i _ ih =>
    intro A hA hc s hs
    obtain ⟨B, s', h1, h2, h3, h4, h5⟩ := change_carries i hA hc hs
    have := ih B h1 h2 s' h3
    omega

/-- **The signature bound.** A diagram that can be undone in `n` crossing changes has
signature at most `2 n` in absolute value. -/
theorem signature_bound {d : Diagram} {L : Layout} (hL : L.fits d = true) {s : Int}
    (hs : Signature (paint d L.bits) s) {n : Nat} (h : Unknots d n) :
    -(2 * n) ≤ s ∧ s ≤ 2 * n :=
  bound h _ ⟨_, .refl _, (fits_spec hL).plain⟩ (fits_spec hL).coherent s hs

end KnotCert
