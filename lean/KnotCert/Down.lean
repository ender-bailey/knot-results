import KnotCert.Transfer

/-! # Every move of `applyMove` carries colourings and signatures along -/

namespace KnotCert

theorem inv_r1 {d e : Diagram} {i r : Nat} (h : applyMove d (.r1 i r) = some e) :
    ∃ c x p q, d[i]? = some c ∧ rot c r = (x, x, p, q) ∧ join p q (d.eraseIdx i) = some e := by
  simp only [applyMove] at h
  cases hc : d[i]? with
  | none => simp [hc] at h
  | some c =>
    obtain ⟨⟨x, x', p, q⟩, hr⟩ : ∃ t, rot c r = t := ⟨_, rfl⟩
    simp only [hc, hr, Option.bind_eq_bind, Option.bind_some, guard, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h
    split at h
    · next hg => exact ⟨c, x, p, q, rfl, by rw [hr, hg.2], by simpa using h⟩
    · exact absurd (show none = some e from h) (by simp)

theorem inv_r2 {d e : Diagram} {i r j s : Nat} (h : applyMove d (.r2 i r j s) = some e) :
    ∃ c c' x y p q p' q', d[i]? = some c ∧ d[j]? = some c' ∧ rot c r = (x, y, p, q) ∧
      rot c' s = (y, x, q', p') ∧ i ≠ j ∧ r % 2 ≠ s % 2 ∧
      join (if q = p' then p else q) (if q' = p' then p else q')
        (rename p' p ((d.eraseIdx (max i j)).eraseIdx (min i j))) = some e ∧ p ≠ p' := by
  simp only [applyMove] at h
  cases hc : d[i]? with
  | none => simp [hc] at h
  | some c =>
  cases hc' : d[j]? with
  | none => simp [hc, hc'] at h
  | some c' =>
    obtain ⟨⟨x, y, p, q⟩, hr⟩ : ∃ t, rot c r = t := ⟨_, rfl⟩
    obtain ⟨⟨y', x', q', p'⟩, hs⟩ : ∃ t, rot c' s = t := ⟨_, rfl⟩
    simp only [hc, hc', hr, hs, Option.bind_eq_bind, Option.bind_some, guard, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
    split at h
    · next hg =>
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hg
      exact ⟨c, c', x, y, p, q, p', q', rfl, rfl, hr, by rw [hs, h2, h3], h1, h4, by simpa using h, h5⟩
    · exact absurd (show none = some e from h) (by simp)

theorem inv_r3 {d e : Diagram} {i r j s k t : Nat} (h : applyMove d (.r3 i r j s k t) = some e) :
    ∃ c₁ c₂ c₃ x y z a a' b b' c c', d[i]? = some c₁ ∧ d[j]? = some c₂ ∧ d[k]? = some c₃ ∧
      rot c₁ r = (x, y, a, a') ∧ rot c₂ s = (y, z, b, b') ∧ rot c₃ t = (z, x, c, c') ∧
      r < 4 ∧ s < 4 ∧ t < 4 ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬(r % 2 = s % 2 ∧ s % 2 = t % 2) ∧
      e = ((d.set i (rot (c', b, x, y) ((4 - r) % 4))).set j
        (rot (a', c, y, z) ((4 - s) % 4))).set k (rot (b', a, z, x) ((4 - t) % 4)) := by
  simp only [applyMove] at h
  cases h1 : d[i]? with
  | none => simp [h1] at h
  | some c₁ =>
  cases h2 : d[j]? with
  | none => simp [h1, h2] at h
  | some c₂ =>
  cases h3 : d[k]? with
  | none => simp [h1, h2, h3] at h
  | some c₃ =>
    obtain ⟨⟨x, y, a, a'⟩, e1⟩ : ∃ t, rot c₁ r = t := ⟨_, rfl⟩
    obtain ⟨⟨y', z, b, b'⟩, e2⟩ : ∃ t, rot c₂ s = t := ⟨_, rfl⟩
    obtain ⟨⟨z', x', c, c'⟩, e3⟩ : ∃ u, rot c₃ t = u := ⟨_, rfl⟩
    simp only [h1, h2, h3, e1, e2, e3, Option.bind_eq_bind, Option.bind_some, guard,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
    split at h
    · next g1 =>
      simp only [Option.pure_def, Option.bind_some] at h
      split at h
      · next g2 =>
        simp only [Option.bind_some] at h
        split at h
        · next g3 =>
          simp only [Option.bind_some, Option.some.injEq] at h
          simp at g3
          obtain ⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩ := g1
          obtain ⟨⟨m1, m2⟩, m3⟩ := g2
          subst m1 m2 m3
          exact ⟨c₁, c₂, c₃, x, y, z, a, a', b, b', c, c', rfl, rfl, rfl, e1, e2, e3, l1, l2, l3,
            l4, l5, l6, by omega, h.symm⟩
        · exact absurd (show none = some e from h) (by simp)
      · exact absurd (show none = some e from h) (by simp)
    · exact absurd (show none = some e from h) (by simp)

/-- Joining edges is renaming, also in the case where nothing is left. -/
theorem join_plain {R : List Coloured} {d e : Diagram} {p q : Nat} (h : Plain R d)
    (hj : join p q d = some e) : Plain (R.map (·.map fun n => if n = q then p else n)) e := by
  simp only [join] at hj
  split at hj
  · split at hj
    · next hd =>
      simp only [List.isEmpty_iff] at hd
      subst hd
      have : R = [] := by have := h.1; simpa using this
      subst this
      simp at hj; subst hj; exact ⟨rfl, by simp⟩
    · simp at hj
  · simp only [Option.some.injEq] at hj
    have := map_plain h fun n => if n = q then p else n
    rw [← hj]; simpa only [rename, beq_iff_eq] using this

theorem lab_eq {C : Coloured} {x y p q : Nat} (h : C.lab = (x, y, p, q)) :
    C.a = x ∧ C.b = y ∧ C.c = p ∧ C.d = q := by
  simpa [Coloured.lab] using h

theorem carries_kink {P : List Coloured} {d e : Diagram} {i r : Nat} (hP : Fits P d)
    (h : applyMove d (.r1 i r) = some e) : Carries P e := by
  obtain ⟨c, x, p, q, hc, hr, hj⟩ := inv_r1 h
  obtain ⟨C, hC, hl, _⟩ := plain_get hP.plain hc
  let D := turns r C
  let R := P.eraseIdx i
  have hD : D.lab = (x, x, p, q) := by rw [turns_lab, hl, hr]
  obtain ⟨ha, hb, hc', hd⟩ := lab_eq hD
  have same : Same P (D :: R) := .trans (.perm (perm_eraseIdx P i C hC)) (same_turns r C R)
  have hocc : occ x (D :: R) ≤ 2 := by
    rw [occ_turns, ← occ_perm (perm_eraseIdx P i C hC)]; exact hP.twice x
  have h0 := occ_nonneg x R
  have hsplit : occ x (D :: R) = (if D.a = x then 1 else 0) + (if D.b = x then 1 else 0) +
    (if D.c = x then 1 else 0) + (if D.d = x then 1 else 0) + occ x R := rfl
  rw [hsplit, ha, hb, hc', hd] at hocc
  simp only [if_true] at hocc
  have hpx : p ≠ x := by intro e; simp only [e, if_true] at hocc; split at hocc <;> omega
  have hqx : q ≠ x := by intro e; simp only [e, if_true] at hocc; split at hocc <;> omega
  have hf : Fresh R x := fresh_of_occ (by simp only [hpx, hqx, if_false] at hocc; omega)
  refine ⟨R.map (·.map fun n => if n = q then p else n),
    ⟨_, .refl _, join_plain (erase_plain hP.plain i) hj⟩, fun ε o => ?_⟩
  have hs : Same (flipAll ε o P) (D.flip ε o :: flipAll ε o R) := same.flip ε o
  have k := kink (C := D.flip ε o) (R := flipAll ε o R) (f := fun n => if n = q then p else n)
    ha hb hc' hd (fresh_flip hf ε o) hpx hqx (fun n hn => by simp [hn]) (by simp)
    (hs.coherent.mp (flip_coherent hP.coherent ε o))
  rw [flip_map]
  exact ⟨k.1, fun s => hs.signature.trans (k.2 s)⟩

theorem path_const {v : Vec} {pairs : List (Nat × Nat)} (h : ∀ x ∈ pairs, v x.1 = v x.2) :
    ∀ (x : Nat) (L : List Nat), isPath pairs (x :: L) = true → ∀ y ∈ x :: L, v y = v x
  | x, [], _, y, hy => by simp at hy; rw [hy]
  | x, z :: L, hp, y, hy => by
    simp only [isPath, Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem,
      decide_eq_true_eq] at hp
    have hz : v z = v x := by
      rcases hp.1 with h1 | h1
      · exact (h _ h1).symm
      · exact h _ h1
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · rw [path_const h z L hp.2 y hy, hz]

theorem corners_const {R : List Coloured} {w o : Bool} {v : Vec} (h : Space (flipAll w o R) v) :
    ∀ x ∈ corners w R, v x.1 = v x.2 := by
  intro x hx
  obtain ⟨C, hC, hx⟩ := List.mem_flatMap.mp hx
  have := h (C.flip w o) (List.mem_map_of_mem hC)
  simp only [Coloured.Flat, Coloured.flip] at this
  split at hx <;> rename_i hw <;> simp only [hw, if_true] at this <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    rcases hx with rfl | rfl <;> simp_all

theorem edge_rot {d : Diagram} {i : Nat} {c : Crossing} (h : d[i]? = some c) (r : Nat) :
    edge d (4 * i + (r + 2) % 4) = (rot c r).2.2.1 ∧
    edge d (4 * i + (r + 3) % 4) = (rot c r).2.2.2 := by
  have period : ∀ (n : Nat) (c : Crossing), rot c (n + 4) = rot c n := by
    intro n; induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; obtain ⟨a, b, c, d⟩ := c; exact ih (b, c, d, a)
  have hm : ∀ (n : Nat), rot c n = rot c (n % 4) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n < 4
      · rw [Nat.mod_eq_of_lt hn]
      · rw [show n = n - 4 + 4 by omega, period, ih _ (by omega)]; congr 1; omega
  have hd : ∀ k, k < 4 → d.getD ((4 * i + k) / 4) (0, 0, 0, 0) = c ∧ (4 * i + k) % 4 = k := by
    intro k hk
    rw [show (4 * i + k) / 4 = i by omega, List.getD_eq_getElem?_getD, h]
    exact ⟨rfl, by omega⟩
  obtain ⟨a, b, c', e⟩ := c
  have h2 := hd ((r + 2) % 4) (by omega); have h3 := hd ((r + 3) % 4) (by omega)
  simp only [edge, h2.1, h2.2, h3.1, h3.2, hm r]
  have : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases this with h | h | h | h
  · rw [show (r + 2) % 4 = 2 by omega, show (r + 3) % 4 = 3 by omega, h]; exact ⟨rfl, rfl⟩
  · rw [show (r + 2) % 4 = 3 by omega, show (r + 3) % 4 = 0 by omega, h]; exact ⟨rfl, rfl⟩
  · rw [show (r + 2) % 4 = 0 by omega, show (r + 3) % 4 = 1 by omega, h]; exact ⟨rfl, rfl⟩
  · rw [show (r + 2) % 4 = 1 by omega, show (r + 3) % 4 = 2 by omega, h]; exact ⟨rfl, rfl⟩

/-- The two-sided face on coloured diagrams, up to turning crossings. -/
theorem bigon_parts {P : List Coloured} {d : Diagram} {i r j s x y p q p' q' : Nat}
    {c c' : Crossing} (hP : Fits P d) (hc : d[i]? = some c) (hc' : d[j]? = some c')
    (hr : rot c r = (x, y, p, q)) (hs : rot c' s = (y, x, q', p')) (hij : i ≠ j)
    (hpar : r % 2 ≠ s % 2) :
    ∃ R A B, Same P (A :: B :: R) ∧ A.lab = (x, y, p, q) ∧ B.lab = (y, x, q', p') ∧
      B.under = !A.under ∧ (∀ n, occ n (A :: B :: R) ≤ 2) ∧
      Plain R ((d.eraseIdx (max i j)).eraseIdx (min i j)) := by
  obtain ⟨C, hC, hl, hu⟩ := plain_get hP.plain hc
  obtain ⟨C', hC', hl', hu'⟩ := plain_get hP.plain hc'
  let R := (P.eraseIdx (max i j)).eraseIdx (min i j)
  have hperm : P.Perm (C :: C' :: R) := by
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · have e1 : max i j = j := by omega
      have e2 : min i j = i := by omega
      have := perm_eraseIdx (P.eraseIdx j) i C (by rw [List.getElem?_eraseIdx_of_lt hlt, hC])
      simp only [R, e1, e2]
      exact (perm_eraseIdx P j C' hC').trans ((this.cons C').trans (.swap _ _ _))
    · have e1 : max i j = i := by omega
      have e2 : min i j = j := by omega
      have := perm_eraseIdx (P.eraseIdx i) j C' (by rw [List.getElem?_eraseIdx_of_lt hlt, hC'])
      simp only [R, e1, e2]
      exact (perm_eraseIdx P i C hC).trans (this.cons C)
  let D := turns r C
  let D' := turns s C'
  have hD : D.lab = (x, y, p, q) := by rw [turns_lab, hl, hr]
  have hD' : D'.lab = (y, x, q', p') := by rw [turns_lab, hl', hs]
  have same : Same P (D :: D' :: R) := .trans (.perm hperm)
    (.trans (same_turns r C _) ((same_turns s C' R).cons D))
  have hocc : ∀ n, occ n (D :: D' :: R) ≤ 2 := by
    intro n
    have h1 : occ n (D :: D' :: R) = occ n (D' :: D :: R) := occ_perm (.swap _ _ _) n
    have h2 : occ n (C' :: D :: R) = occ n (D :: C' :: R) := occ_perm (.swap _ _ _) n
    rw [h1, occ_turns, h2, occ_turns, ← occ_perm hperm]; exact hP.twice n
  refine ⟨R, D, D', same, hD, hD', ?_, hocc, erase_plain (erase_plain hP.plain _) _⟩
  rw [turns_under, turns_under, hu, hu']
  have h1 : (s % 2 == 0) = !(r % 2 == 0) := by
    rcases Nat.mod_two_eq_zero_or_one r with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one s with h' | h' <;> simp [h, h'] <;> omega
  rw [h1]; cases (r % 2 == 0) <;> rfl

theorem carries_bigon {L : Layout} {path : List Nat} {d e : Diagram} {i r j s : Nat}
    (hP : Fits (paint d L.bits) d) (hk : keepsTogether d L path (.r2 i r j s) = true)
    (h : applyMove d (.r2 i r j s) = some e) : Carries (paint d L.bits) e := by
  obtain ⟨c, c', x, y, p, q, p', q', hc, hc', hr, hs, hij, hpar, hj, _⟩ := inv_r2 h
  generalize hPd : paint d L.bits = P at hP
  obtain ⟨C, hC, hl, hu⟩ := plain_get hP.plain hc
  obtain ⟨C', hC', hl', hu'⟩ := plain_get hP.plain hc'
  let R := (P.eraseIdx (max i j)).eraseIdx (min i j)
  have hperm : P.Perm (C :: C' :: R) := by
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · have e1 : max i j = j := by omega
      have e2 : min i j = i := by omega
      have := perm_eraseIdx (P.eraseIdx j) i C (by rw [List.getElem?_eraseIdx_of_lt hlt, hC])
      simp only [R, e1, e2]
      exact (perm_eraseIdx P j C' hC').trans ((this.cons C').trans (.swap _ _ _))
    · have e1 : max i j = i := by omega
      have e2 : min i j = j := by omega
      have := perm_eraseIdx (P.eraseIdx i) j C' (by rw [List.getElem?_eraseIdx_of_lt hlt, hC'])
      simp only [R, e1, e2]
      exact (perm_eraseIdx P i C hC).trans (this.cons C)
  let D := turns r C
  let D' := turns s C'
  have hD : D.lab = (x, y, p, q) := by rw [turns_lab, hl, hr]
  have hD' : D'.lab = (y, x, q', p') := by rw [turns_lab, hl', hs]
  have same : Same P (D :: D' :: R) := .trans (.perm hperm)
    (.trans (same_turns r C _) ((same_turns s C' R).cons D))
  have hocc : ∀ n, occ n (D :: D' :: R) ≤ 2 := by
    intro n
    have h1 : occ n (D :: D' :: R) = occ n (D' :: D :: R) := occ_perm (.swap _ _ _) n
    have h2 : occ n (C' :: D :: R) = occ n (D :: C' :: R) := occ_perm (.swap _ _ _) n
    rw [h1, occ_turns, h2, occ_turns, ← occ_perm hperm]; exact hP.twice n
  obtain ⟨ha, hb, hc1, hd⟩ := lab_eq hD
  obtain ⟨ha', hb', hc1', hd'⟩ := lab_eq hD'
  have hsplit : ∀ n, (if x = n then 1 else 0) + (if y = n then 1 else 0) +
      (if p = n then 1 else 0) + (if q = n then 1 else 0) + ((if y = n then 1 else 0) +
      (if x = n then 1 else 0) + (if q' = n then 1 else 0) + (if p' = n then 1 else 0) +
      occ n R) ≤ (2 : Int) := by
    intro n; have := hocc n
    have e : occ n (D :: D' :: R) = (if D.a = n then 1 else 0) + (if D.b = n then 1 else 0) +
      (if D.c = n then 1 else 0) + (if D.d = n then 1 else 0) + ((if D'.a = n then 1 else 0) +
      (if D'.b = n then 1 else 0) + (if D'.c = n then 1 else 0) + (if D'.d = n then 1 else 0) +
      occ n R) := rfl
    rwa [e, ha, hb, hc1, hd, ha', hb', hc1', hd'] at this
  have ox := hsplit x; have oy := hsplit y
  have nx := occ_nonneg x R; have ny := occ_nonneg y R
  simp only [if_true] at ox oy
  have hyx : y ≠ x := by intro e; simp only [e, if_true] at ox; (repeat' split at ox) <;> omega
  have hxy := hyx.symm
  simp only [hyx, hxy, if_false] at ox oy
  have hpx : p ≠ x := by intro e; simp only [e, if_true] at ox; (repeat' split at ox) <;> omega
  have hqx : q ≠ x := by intro e; simp only [e, if_true] at ox; (repeat' split at ox) <;> omega
  have hpx' : p' ≠ x := by intro e; simp only [e, if_true] at ox; (repeat' split at ox) <;> omega
  have hqx' : q' ≠ x := by intro e; simp only [e, if_true] at ox; (repeat' split at ox) <;> omega
  have hpy : p ≠ y := by intro e; simp only [e, if_true] at oy; (repeat' split at oy) <;> omega
  have hqy : q ≠ y := by intro e; simp only [e, if_true] at oy; (repeat' split at oy) <;> omega
  have hpy' : p' ≠ y := by intro e; simp only [e, if_true] at oy; (repeat' split at oy) <;> omega
  have hqy' : q' ≠ y := by intro e; simp only [e, if_true] at oy; (repeat' split at oy) <;> omega
  simp only [hpx, hqx, hpx', hqx', if_false] at ox
  simp only [hpy, hqy, hpy', hqy', if_false] at oy
  have fx : Fresh R x := fresh_of_occ (by omega)
  have fy : Fresh R y := fresh_of_occ (by omega)
  -- the renaming, in two steps
  let q₁ := if q = p' then p else q
  let q₂ := if q' = p' then p else q'
  let f₁ : Nat → Nat := fun n => if n = p' then p else n
  let f₂ : Nat → Nat := fun n => if n = q₂ then q₁ else n
  have hplain : Plain ((R.map (·.map f₁)).map (·.map f₂)) e := by
    refine join_plain (d := rename p' p ((d.eraseIdx (max i j)).eraseIdx (min i j))) ?_ hj
    have := map_plain (erase_plain (erase_plain hP.plain (max i j)) (min i j)) f₁
    simpa only [rename, beq_iff_eq, f₁] using this
  have hcomp : (R.map (·.map f₁)).map (·.map f₂) = R.map (·.map fun n => f₂ (f₁ n)) := by
    simp only [List.map_map]; rfl
  rw [hcomp] at hplain
  -- the path round the face
  have hface : ∀ ε o, (D.flip ε o).white = true → ∀ v, Space (flipAll ε o R) v → v p = v q := by
    intro ε o hw v hv
    simp only [keepsTogether, hPd, hC, Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨hhead, hlast⟩, hpath⟩ := hk
    have hw0 : (C.white == (r % 2 == 0)) = ε := by
      have : (D.white == ε) = true := hw
      rw [turns_white] at this; simpa using this
    rw [hw0] at hpath
    rw [(edge_rot hc r).1, hr] at hhead
    rw [(edge_rot hc r).2, hr] at hlast
    cases path with
    | nil => simp at hhead
    | cons z Z =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact (path_const (corners_const hv) z Z hpath q (List.mem_of_getLast? hlast)).symm
  refine ⟨_, ⟨_, .refl _, hplain⟩, fun ε o => ?_⟩
  have hs' : Same (flipAll ε o P) (D.flip ε o :: D'.flip ε o :: flipAll ε o R) := same.flip ε o
  have hco := hs'.coherent.mp (flip_coherent hP.coherent ε o)
  have huu : D'.under = !D.under := by
    rw [turns_under, turns_under, hu, hu']
    have h1 : (s % 2 == 0) = !(r % 2 == 0) := by
      rcases Nat.mod_two_eq_zero_or_one r with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one s with h' | h' <;> simp [h, h'] <;> omega
    rw [h1]; cases (r % 2 == 0) <;> rfl
  have eD : D.flip ε o = ⟨x, y, p, q, D.under, (D.flip ε o).white, (D.flip ε o).ac,
      (D.flip ε o).bd⟩ := by rw [← ha, ← hb, ← hc1, ← hd]; rfl
  have eD' : D'.flip ε o = ⟨y, x, q', p', !D.under, (D'.flip ε o).white, (D'.flip ε o).ac,
      (D'.flip ε o).bd⟩ := by rw [← ha', ← hb', ← hc1', ← hd', ← huu]; rfl
  have hf2 := hface ε o
  rw [eD, eD'] at hs' hco
  have k := bigon (f := fun n => f₂ (f₁ n)) (fresh_flip fx ε o) (fresh_flip fy ε o) hxy
    ⟨hpx, hpy⟩ ⟨hqx, hqy⟩ ⟨hpx', hpy'⟩ ⟨hqx', hqy'⟩
    (by simp only [f₁, if_true]; congr 1; split <;> rfl)
    (by simp only [f₁, f₂]; show (if q₂ = q₂ then q₁ else q₂) = if q₁ = q₂ then q₁ else q₁; simp)
    (by
      intro v h1 h2 n
      have a1 : ∀ m, v (f₁ m) = v m := by
        intro m; simp only [f₁]; split
        · next hm => rw [hm, h1]
        · rfl
      have a2 : v q₁ = v q := a1 q
      have a3 : v q₂ = v q' := a1 q'
      have a4 : ∀ m, v (f₂ m) = v m := by
        intro m; simp only [f₂]; split
        · next hm => rw [hm, a2, a3, h2]
        · rfl
      rw [a4, a1]) hf2 hco
  rw [flip_map]
  exact ⟨k.1, fun s => hs'.signature.trans (k.2 s)⟩

end KnotCert
