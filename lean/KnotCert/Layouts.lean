import KnotCert.Reidemeister

/-!
# What a valid layout gives

Colours and directions from a layout are coherent, no edge is used more than
twice, and any other coherent choice only swaps the colours or the direction.
-/

namespace KnotCert

def Coloured.lab (C : Coloured) : Crossing := (C.a, C.b, C.c, C.d)

/-- `A` is the plain diagram `d` with colours and directions added. -/
def Plain (A : List Coloured) (d : Diagram) : Prop :=
  A.map Coloured.lab = d ∧ ∀ C ∈ A, C.under = true

def flipAll (e o : Bool) (A : List Coloured) : List Coloured := A.map (·.flip e o)

theorem paint_plain : ∀ (d : Diagram) (bits), bits.length = d.length → Plain (paint d bits) d
  | [], [], _ => ⟨rfl, by simp [paint]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (a, b, c, e) :: d, (w, o, p) :: bits, h => by
    have := paint_plain d bits (by simpa using h)
    exact ⟨by simp only [paint, List.map_cons, this.1]; rfl, by
      intro C hC
      rcases List.mem_cons.mp hC with rfl | hC
      · rfl
      · exact this.2 C hC⟩

/-! ## Sums over ends -/

def allEnds (A : List Coloured) : List End := A.flatMap Coloured.ends

def endSum (f : End → Int) : List End → Int
  | [] => 0
  | h :: R => f h + endSum f R

theorem endSum_append (f) (A B : List End) : endSum f (A ++ B) = endSum f A + endSum f B := by
  induction A with
  | nil => simp [endSum]
  | cons _ _ ih => simp only [List.cons_append, endSum, ih]; omega

theorem endSum_perm (f) {A B : List End} (h : A.Perm B) : endSum f A = endSum f B := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [endSum, ih]
  | swap => simp only [endSum]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem total_ends (g : Nat → Int) (A : List Coloured) :
    total (·.sides g) A = endSum (fun h => sg h.2.1 * g h.1) (allEnds A) ∧
    total (·.flow g) A = endSum (fun h => sg h.2.2 * g h.1) (allEnds A) := by
  induction A with
  | nil => exact ⟨rfl, rfl⟩
  | cons C R ih =>
    simp only [allEnds, List.flatMap_cons, endSum_append] at *
    simp only [total, ih.1, ih.2]
    constructor
    · generalize endSum _ (R.flatMap _) = T
      simp only [Coloured.ends, endSum, Coloured.sides, sg_not]; grind
    · generalize endSum _ (R.flatMap _) = T
      simp only [Coloured.ends, endSum, Coloured.flow, sg_not]; grind

def both (E : List End) : List End := E.flatMap fun h => [h, opposite h]

theorem pairUp_perm : ∀ (n : Nat) (H E : List End), pairUp n H = some E → H.Perm (both E)
  | _, [], E, h => by simp [pairUp] at h; subst h; exact .refl _
  | 0, _ :: _, _, h => by simp [pairUp] at h
  | n + 1, x :: H, E, h => by
    simp only [pairUp] at h
    split at h
    · next hc =>
      cases hp : pairUp n (H.erase (opposite x)) with
      | none => simp [hp] at h
      | some E' =>
        simp only [hp, Option.map_some, Option.some.injEq] at h
        subst h
        have := pairUp_perm n _ E' hp
        have hm : opposite x ∈ H := by simpa using hc
        exact ((List.perm_cons_erase hm).cons x).trans ((this.cons _).cons _)
    · simp at h

/-- How often an edge is used. -/
def occ (n : Nat) (A : List Coloured) : Int :=
  total (fun C => (if C.a = n then 1 else 0) + (if C.b = n then 1 else 0) +
    (if C.c = n then 1 else 0) + (if C.d = n then 1 else 0)) A

theorem occ_ends (n : Nat) (A : List Coloured) :
    occ n A = endSum (fun h => if h.1 = n then 1 else 0) (allEnds A) := by
  induction A with
  | nil => rfl
  | cons C R ih =>
    simp only [occ, allEnds, List.flatMap_cons, endSum_append] at *
    simp only [total, ih, Coloured.ends, endSum]; omega

theorem occ_nonneg (n : Nat) (A : List Coloured) : 0 ≤ occ n A := by
  induction A with
  | nil => exact Int.le_refl _
  | cons C R ih => simp only [occ, total] at *; split <;> split <;> split <;> split <;> omega

theorem fresh_of_occ {n : Nat} {A : List Coloured} (h : occ n A ≤ 0) : Fresh A n := by
  induction A with
  | nil => intro C hC; simp at hC
  | cons C R ih =>
    have h1 := occ_nonneg n R
    simp only [occ, total] at h h1 ih
    intro D hD
    rcases List.mem_cons.mp hD with rfl | hD
    · simp only [Coloured.Avoids]
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
        simp only [e, if_true] at h <;> repeat' split at h
      all_goals omega
    · refine ih ?_ D hD
      revert h; repeat' split
      all_goals omega

theorem distinct_nodup : ∀ (L : List Nat), distinct L = true → L.Nodup
  | [], _ => .nil
  | x :: L, h => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, distinct_nodup L h.2⟩

theorem both_occ (n : Nat) : ∀ (E : List End), (E.map (·.1)).Nodup →
    (endSum (fun h => if h.1 = n then 1 else 0) (both E) ≤ 2) ∧
    (n ∉ E.map (·.1) → endSum (fun h => if h.1 = n then 1 else 0) (both E) = 0)
  | [], _ => ⟨by simp [both, endSum], fun _ => rfl⟩
  | h :: E, hn => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have ih := both_occ n E hn.2
    have e : both (h :: E) = h :: opposite h :: both E := rfl
    rw [e]; simp only [endSum, opposite]
    constructor
    · by_cases hh : h.1 = n
      · have := ih.2 (hh ▸ hn.1); simp only [hh, if_true]; omega
      · have := ih.1; simp only [hh, if_false]; omega
    · intro hm
      simp only [List.map_cons, List.mem_cons, not_or] at hm
      have := ih.2 hm.2
      have hh : ¬ h.1 = n := fun e => hm.1 e.symm
      simp only [hh, if_false]; omega

theorem both_zero (f : End → Int) (hf : ∀ h, f (opposite h) = -f h) (E : List End) :
    endSum f (both E) = 0 := by
  induction E with
  | nil => rfl
  | cons h E ih =>
    have e : both (h :: E) = h :: opposite h :: both E := rfl
    rw [e]; simp only [endSum, hf, ih]; omega

/-- Values that agree across each crossing agree everywhere: there is one component. -/
def Connected (A : List Coloured) : Prop :=
  ∀ s : Nat → Bool, (∀ C ∈ A, s C.a = s C.c ∧ s C.b = s C.d) →
    ∃ e, ∀ C ∈ A, s C.a = e ∧ s C.b = e ∧ s C.c = e ∧ s C.d = e

theorem edge_across {d : Diagram} {s : Nat → Bool}
    (h : ∀ c ∈ d, s c.1 = s c.2.2.1 ∧ s c.2.1 = s c.2.2.2) {t : Nat} (ht : t / 4 < d.length) :
    s (edge d (round t 2)) = s (edge d t) := by
  have hm : d.getD (t / 4) (0, 0, 0, 0) ∈ d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; exact List.getElem_mem _
  have := h _ hm
  have e1 : round t 2 / 4 = t / 4 := by simp only [round]; omega
  have e2 : round t 2 % 4 = (t + 2) % 4 := by simp only [round]; omega
  simp only [edge, e1, e2]
  generalize d.getD (t / 4) (0, 0, 0, 0) = c at *
  obtain ⟨a, b, c, e⟩ := c
  have : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases this with h | h | h | h
  · rw [show (t + 2) % 4 = 2 by omega, h]; simp_all
  · rw [show (t + 2) % 4 = 3 by omega, h]; simp_all
  · rw [show (t + 2) % 4 = 0 by omega, h]; simp_all
  · rw [show (t + 2) % 4 = 1 by omega, h]; simp_all

theorem follows_const {d : Diagram} {s : Nat → Bool}
    (h : ∀ c ∈ d, s c.1 = s c.2.2.1 ∧ s c.2.1 = s c.2.2.2) :
    ∀ (x : Nat) (W : List Nat), follows d (x :: W) = true →
      ∀ y ∈ x :: W, s (edge d y) = s (edge d x)
  | x, [], _, y, hy => by simp at hy; rw [hy]
  | x, t :: W, hw, y, hy => by
    simp only [follows, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · rw [follows_const h t W hw.2 y hy, ← hw.1.2, edge_across h hw.1.1]

structure Fits (A : List Coloured) (d : Diagram) : Prop where
  plain : Plain A d
  coherent : Coherent A
  twice : ∀ n, occ n A ≤ 2
  connected : Connected A

theorem fits_spec {L : Layout} {d : Diagram} (h : L.fits d = true) : Fits (paint d L.bits) d := by
  simp only [Layout.fits, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hlen, hpair⟩, hwalk⟩, _⟩, _⟩, _⟩, _⟩ := h
  have hp := paint_plain d L.bits hlen
  split at hpair
  · contradiction
  next E hE =>
  have hperm := pairUp_perm _ _ _ hE
  simp only [Bool.and_eq_true] at hpair
  have hn := distinct_nodup _ hpair.1
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro g
    rw [(total_ends g _).1, (total_ends g _).2, allEnds, endSum_perm _ hperm, endSum_perm _ hperm]
    exact ⟨both_zero _ (fun h => by simp only [opposite, sg_not]; grind) E,
      both_zero _ (fun h => by simp only [opposite, sg_not]; grind) E⟩
  · intro n
    rw [occ_ends, allEnds, endSum_perm _ hperm]
    exact (both_occ n E hn).1
  · intro s hs
    have hd : ∀ c ∈ d, s c.1 = s c.2.2.1 ∧ s c.2.1 = s c.2.2.2 := by
      intro c hc
      rw [← hp.1] at hc
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hc
      exact hs C hC
    have used : ∀ x ∈ allEnds (paint d L.bits), ∃ y ∈ L.walk, edge d y = x.1 := by
      intro x hx
      have := hperm.mem_iff.mp hx
      simp only [both, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at this
      obtain ⟨y, hy, hxy⟩ := this
      have hy' := List.all_eq_true.mp hpair.2 y hy
      simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hy'
      rcases hxy with rfl | rfl
      · exact hy'
      · exact hy'
    cases hW : L.walk with
    | nil =>
      refine ⟨true, fun C hC => ?_⟩
      obtain ⟨y, hy, _⟩ := used (C.a, C.white, C.ac)
        (List.mem_flatMap.mpr ⟨C, hC, by simp [Coloured.ends]⟩)
      simp [hW] at hy
    | cons x W =>
      refine ⟨s (edge d x), fun C hC => ?_⟩
      have key : ∀ z ∈ C.ends, s z.1 = s (edge d x) := by
        intro z hz
        obtain ⟨y, hy, hyz⟩ := used z (List.mem_flatMap.mpr ⟨C, hC, hz⟩)
        rw [← hyz]; rw [hW] at hy hwalk
        exact follows_const hd x W hwalk y hy
      simp only [Coloured.ends, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at key
      exact key

/-! ## Only two choices of colours and two of direction -/

/-- An edge at one end, with the bits given by two choices. -/
abbrev Twin := Nat × Bool × Bool

def twinSum (f : Twin → Int) : List Twin → Int
  | [] => 0
  | h :: R => f h + twinSum f R

theorem twins_agree {K : List Twin} {n : Nat}
    (h2 : twinSum (fun k => if k.1 = n then 1 else 0) K ≤ 2)
    (h : twinSum (fun k => sg k.2.1 * at_ n k.1) K = 0)
    (h' : twinSum (fun k => sg k.2.2 * at_ n k.1) K = 0) :
    ∃ r, ∀ k ∈ K, k.1 = n → (k.2.1 == k.2.2) = r := by
  have filt : ∀ K : List Twin,
      twinSum (fun k => if k.1 = n then 1 else 0) K = (K.filter (·.1 == n)).length ∧
      twinSum (fun k => sg k.2.1 * at_ n k.1) K =
        twinSum (fun k => sg k.2.1) (K.filter (·.1 == n)) ∧
      twinSum (fun k => sg k.2.2 * at_ n k.1) K =
        twinSum (fun k => sg k.2.2) (K.filter (·.1 == n)) := by
    intro K
    induction K with
    | nil => simp [twinSum]
    | cons k K ih =>
      by_cases hk : k.1 = n
      · have e : at_ n n = 1 := by simp [at_]
        simp only [twinSum, ih.1, ih.2.1, ih.2.2, List.filter_cons, hk, e, beq_self_eq_true,
          if_true, List.length_cons]
        refine ⟨by omega, by omega, by omega⟩
      · have : (k.1 == n) = false := by simpa using hk
        have e : at_ n k.1 = 0 := by simp [at_, hk]
        simp only [twinSum, ih.1, ih.2.1, ih.2.2, List.filter_cons, hk, e, this, if_false]
        refine ⟨by simp, by simp, by simp⟩
  rw [(filt K).1] at h2; rw [(filt K).2.1] at h; rw [(filt K).2.2] at h'
  have mem : ∀ k ∈ K, k.1 = n → k ∈ K.filter (·.1 == n) := fun k hk e =>
    List.mem_filter.mpr ⟨hk, by simpa using e⟩
  generalize K.filter (·.1 == n) = F at *
  match F with
  | [] => exact ⟨true, fun k hk e => by have := mem k hk e; simp at this⟩
  | [x] =>
    simp only [twinSum] at h; exfalso; revert h; cases x.2.1 <;> simp [sg]
  | [x, y] =>
    refine ⟨x.2.1 == x.2.2, fun k hk e => ?_⟩
    have hm := mem k hk e
    simp only [twinSum] at h h'
    have h1 : x.2.1 = !y.2.1 := sg_neg (by omega)
    have h3 : x.2.2 = !y.2.2 := sg_neg (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · rfl
    · rw [h1, h3]; cases k.2.1 <;> cases k.2.2 <;> rfl
  | _ :: _ :: _ :: _ => simp at h2; omega

/-- The same crossings with possibly different bits. -/
def Alike : List Coloured → List Coloured → Prop
  | [], [] => True
  | C :: A, D :: B => C.lab = D.lab ∧ C.under = D.under ∧ Alike A B
  | _, _ => False

def twinsW : List Coloured → List Coloured → List Twin
  | C :: A, D :: B => (C.a, C.white, D.white) :: (C.b, !C.white, !D.white) ::
      (C.c, C.white, D.white) :: (C.d, !C.white, !D.white) :: twinsW A B
  | _, _ => []

def twinsD : List Coloured → List Coloured → List Twin
  | C :: A, D :: B => (C.a, C.ac, D.ac) :: (C.b, C.bd, D.bd) ::
      (C.c, !C.ac, !D.ac) :: (C.d, !C.bd, !D.bd) :: twinsD A B
  | _, _ => []

theorem twin_sums : ∀ (A B : List Coloured), Alike A B → ∀ (n : Nat) (g : Nat → Int),
    twinSum (fun k => if k.1 = n then 1 else 0) (twinsW A B) = occ n A ∧
    twinSum (fun k => if k.1 = n then 1 else 0) (twinsD A B) = occ n A ∧
    twinSum (fun k => sg k.2.1 * g k.1) (twinsW A B) = total (·.sides g) A ∧
    twinSum (fun k => sg k.2.2 * g k.1) (twinsW A B) = total (·.sides g) B ∧
    twinSum (fun k => sg k.2.1 * g k.1) (twinsD A B) = total (·.flow g) A ∧
    twinSum (fun k => sg k.2.2 * g k.1) (twinsD A B) = total (·.flow g) B
  | [], [], _, _, _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | C :: A, D :: B, h, n, g => by
    have ih := twin_sums A B h.2.2 n g
    have hl := h.1
    simp only [Coloured.lab, Prod.mk.injEq] at hl
    simp only [occ] at ih ⊢
    simp only [twinsW, twinsD, twinSum, total, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1,
      ih.2.2.2.2.2, Coloured.sides, Coloured.flow, sg_not, ← hl.1, ← hl.2.1, ← hl.2.2.1,
      ← hl.2.2.2]
    refine ⟨by omega, by omega, by grind, by grind, by grind, by grind⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

theorem ratio {K : List Twin} (h2 : ∀ n, twinSum (fun k => if k.1 = n then 1 else 0) K ≤ 2)
    (h : ∀ g : Nat → Int, twinSum (fun k => sg k.2.1 * g k.1) K = 0)
    (h' : ∀ g : Nat → Int, twinSum (fun k => sg k.2.2 * g k.1) K = 0) :
    ∃ s : Nat → Bool, ∀ k ∈ K, s k.1 = (k.2.1 == k.2.2) := by
  have := fun n => twins_agree (h2 n) (h _) (h' _)
  exact ⟨fun n => (this n).choose, fun k hk => ((this k.1).choose_spec k hk rfl).symm⟩

theorem twins_mem : ∀ (A B : List Coloured), Alike A B → ∀ C ∈ A, ∃ D ∈ B,
    (∀ k ∈ [(C.a, C.white, D.white), (C.b, !C.white, !D.white), (C.c, C.white, D.white),
      (C.d, !C.white, !D.white)], k ∈ twinsW A B) ∧
    (∀ k ∈ [(C.a, C.ac, D.ac), (C.b, C.bd, D.bd), (C.c, !C.ac, !D.ac), (C.d, !C.bd, !D.bd)],
      k ∈ twinsD A B)
  | [], [], _, _, hC => by simp at hC
  | C :: A, D :: B, h, C', hC => by
    rcases List.mem_cons.mp hC with rfl | hC
    · refine ⟨D, by simp, fun k hk => ?_, fun k hk => ?_⟩ <;>
        simp only [twinsW, twinsD, List.mem_cons, List.not_mem_nil, or_false] at * <;> grind
    · obtain ⟨D', hD, h1, h2⟩ := twins_mem A B h.2.2 C' hC
      exact ⟨D', by simp [hD], fun k hk => by simp [twinsW, h1 k hk],
        fun k hk => by simp [twinsD, h2 k hk]⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

theorem flip_of_ratio : ∀ (A B : List Coloured), Alike A B → ∀ {e o : Bool},
    (∀ k ∈ twinsW A B, (k.2.1 == k.2.2) = e) → (∀ k ∈ twinsD A B, (k.2.1 == k.2.2) = o) →
    B = flipAll e o A
  | [], [], _, _, _, _, _ => rfl
  | C :: A, D :: B, h, e, o, hw, hd => by
    have ih := flip_of_ratio A B h.2.2 (e := e) (o := o)
      (fun k hk => hw k (by simp [twinsW, hk])) (fun k hk => hd k (by simp [twinsD, hk]))
    have h1 := hw (C.a, C.white, D.white) (by simp [twinsW])
    have h2 := hd (C.a, C.ac, D.ac) (by simp [twinsD])
    have h3 := hd (C.b, C.bd, D.bd) (by simp [twinsD])
    simp only [flipAll, List.map_cons] at ih ⊢
    rw [← ih]
    congr 1
    obtain ⟨hl, hu, _⟩ := h
    rcases C with ⟨a, b, c, d, u, w, q, r⟩
    rcases D with ⟨a', b', c', d', u', w', q', r'⟩
    simp only [Coloured.lab, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hl
    simp only at h1 h2 h3 hu
    subst hu h1 h2
    simp only [Coloured.flip, Coloured.mk.injEq, true_and]
    refine ⟨by cases w <;> cases w' <;> rfl, by cases q <;> cases q' <;> rfl, ?_⟩
    rw [← h3]; cases r <;> cases r' <;> rfl
  | [], _ :: _, h, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _ => h.elim

theorem unique {A B : List Coloured} (h : Alike A B) (hA : Coherent A) (hB : Coherent B)
    (h2 : ∀ n, occ n A ≤ 2) (hc : Connected A) : ∃ e o, B = flipAll e o A := by
  have T := twin_sums A B h
  obtain ⟨s, hs⟩ := ratio (K := twinsW A B) (fun n => by rw [(T n (fun _ => 0)).1]; exact h2 n)
    (fun g => by rw [(T 0 g).2.2.1]; exact (hA g).1)
    (fun g => by rw [(T 0 g).2.2.2.1]; exact (hB g).1)
  obtain ⟨t, ht⟩ := ratio (K := twinsD A B) (fun n => by rw [(T n (fun _ => 0)).2.1]; exact h2 n)
    (fun g => by rw [(T 0 g).2.2.2.2.1]; exact (hA g).2)
    (fun g => by rw [(T 0 g).2.2.2.2.2]; exact (hB g).2)
  obtain ⟨e, he⟩ := hc s fun C hC => by
    obtain ⟨D, _, h1, _⟩ := twins_mem A B h C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h1
    rw [hs _ h1.1, hs _ h1.2.1, hs _ h1.2.2.1, hs _ h1.2.2.2]; exact ⟨rfl, rfl⟩
  obtain ⟨o, ho⟩ := hc t fun C hC => by
    obtain ⟨D, _, _, h1⟩ := twins_mem A B h C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h1
    rw [ht _ h1.1, ht _ h1.2.1, ht _ h1.2.2.1, ht _ h1.2.2.2]
    exact ⟨by cases C.ac <;> cases D.ac <;> rfl, by cases C.bd <;> cases D.bd <;> rfl⟩
  have lab : ∀ (A B : List Coloured) (k : Twin), k ∈ twinsW A B ∨ k ∈ twinsD A B →
      ∃ C ∈ A, k.1 = C.a ∨ k.1 = C.b ∨ k.1 = C.c ∨ k.1 = C.d := by
    intro A
    induction A with
    | nil => intro B k hk; simp [twinsW, twinsD] at hk
    | cons C A ih =>
      intro B k hk
      cases B with
      | nil => simp [twinsW, twinsD] at hk
      | cons D B =>
        simp only [twinsW, twinsD, List.mem_cons] at hk
        by_cases hr : k ∈ twinsW A B ∨ k ∈ twinsD A B
        · obtain ⟨C', h1, h2⟩ := ih B k hr; exact ⟨C', by simp [h1], h2⟩
        · refine ⟨C, by simp, ?_⟩
          rcases hk with (h | h | h | h | h) | (h | h | h | h | h) <;> first
            | (subst h; simp; done)
            | exact (hr (Or.inl h)).elim
            | exact (hr (Or.inr h)).elim
  refine ⟨e, o, flip_of_ratio A B h (fun k hk => ?_) (fun k hk => ?_)⟩
  · obtain ⟨C, hC, h1⟩ := lab A B k (Or.inl hk)
    rw [← hs k hk]; have := he C hC
    rcases h1 with h | h | h | h <;> rw [h] <;> simp [this]
  · obtain ⟨C, hC, h1⟩ := lab A B k (Or.inr hk)
    rw [← ht k hk]; have := ho C hC
    rcases h1 with h | h | h | h <;> rw [h] <;> simp [this]

end KnotCert
