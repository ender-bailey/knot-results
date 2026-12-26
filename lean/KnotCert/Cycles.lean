/-!
# Going round, with detours

Lists of places in which each leads to the next, `Walk`, and closed ones, `Cyc`. When some places
are left out, a closed walk through the others can be filled in with detours, and the other way round.
-/

namespace KnotCert

/-- From `s` through the list to `t`. -/
def Walk (S : Nat → Nat → Prop) : Nat → List Nat → Nat → Prop
  | s, [], t => S s t
  | s, r :: rs, t => S s r ∧ Walk S r rs t

def Cyc (S : Nat → Nat → Prop) : List Nat → Prop
  | [] => False
  | x :: xs => Walk S x xs x

variable {S : Nat → Nat → Prop}

theorem walk_append {b t : Nat} {bs : List Nat} : ∀ {as : List Nat} {s : Nat},
    Walk S s (as ++ b :: bs) t ↔ Walk S s as b ∧ Walk S b bs t
  | [], s => by simp [Walk]
  | a :: as, s => by simp only [List.cons_append, Walk, walk_append (as := as), and_assoc]

theorem Walk.mono {S' : Nat → Nat → Prop} : ∀ {xs : List Nat} {s t : Nat}, Walk S s xs t →
    (∀ a ∈ s :: xs, ∀ b ∈ t :: xs, S a b → S' a b) → Walk S' s xs t
  | [], s, t, h, hS => hS s (by simp) t (by simp) h
  | x :: xs, s, t, h, hS => ⟨hS s (by simp) x (by simp) h.1, h.2.mono fun a ha b hb =>
      hS a (List.mem_cons_of_mem _ ha) b (by simp only [List.mem_cons] at hb ⊢; rcases hb with h | h <;> simp [h])⟩

theorem Cyc.mono {S' : Nat → Nat → Prop} : ∀ {f : List Nat}, Cyc S f → (∀ a ∈ f, ∀ b ∈ f, S a b → S' a b) → Cyc S' f
  | [], h, _ => h
  | _ :: _, h, hS => Walk.mono h hS

/-- A closed walk can start anywhere. -/
theorem Cyc.turn {x : Nat} {bs : List Nat} : ∀ {as : List Nat}, Cyc S (as ++ x :: bs) → Walk S x (bs ++ as) x
  | [], h => by rw [List.append_nil]; exact h
  | a :: as, h => by
    obtain ⟨h1, h2⟩ := walk_append.mp (show Walk S a (as ++ x :: bs) a from h)
    exact walk_append.mpr ⟨h2, h1⟩

/-- A property that each step keeps holds all the way. -/
theorem Walk.keep {P : Nat → Prop} (hP : ∀ a b, S a b → P a → P b) : ∀ {xs : List Nat} {s t : Nat},
    Walk S s xs t → P s → P t ∧ ∀ x ∈ xs, P x
  | [], s, t, h, hs => ⟨hP s t h hs, by simp⟩
  | x :: xs, s, t, h, hs => by
    have hx := hP s x h.1 hs
    obtain ⟨h1, h2⟩ := h.2.keep hP hx
    exact ⟨h1, fun y hy => (List.mem_cons.mp hy).elim (· ▸ hx) (h2 y)⟩

theorem Cyc.keep {P : Nat → Prop} (hP : ∀ a b, S a b → P a → P b) {f : List Nat} (h : Cyc S f) {x : Nat} (hx : x ∈ f)
    (h1 : P x) : ∀ y ∈ f, P y := by
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem hx
  have := h.turn.keep hP h1
  intro y hy
  simp only [List.mem_append, List.mem_cons] at hy
  rcases hy with h | h | h
  · exact this.2 y (List.mem_append_right _ h)
  · exact h ▸ h1
  · exact this.2 y (List.mem_append_left _ h)

def Det (S : Nat → Nat → Prop) : Prop := ∀ s t t', S s t → S s t' → t = t'

/-- The step from a place of a closed walk stays in it. -/
theorem Cyc.closed (hS : Det S) {f : List Nat} (h : Cyc S f) {a b : Nat} (ha : a ∈ f) (hab : S a b) : b ∈ f := by
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem ha
  have := h.turn
  cases hl : bs ++ as with
  | nil =>
    rw [hl] at this
    have := hS a b a hab this
    simp [this]
  | cons c cs =>
    rw [hl] at this
    have hc := hS a b c hab this.1
    have : c ∈ bs ++ as := by rw [hl]; simp
    subst hc
    simp only [List.mem_append, List.mem_cons] at this ⊢
    rcases this with h | h <;> simp [h]

theorem Cyc.sub (hS : Det S) {f g : List Nat} (hf : Cyc S f) (hg : Cyc S g) {x : Nat} (h1 : x ∈ f) (h2 : x ∈ g) :
    ∀ y ∈ f, y ∈ g :=
  hf.keep (P := (· ∈ g)) (fun _ _ hab ha => hg.closed hS ha hab) h1 h2

/-- The same places fall into the same number of closed walks, however they are listed. -/
theorem cycles_count (hS : Det S) : ∀ {F G : List (List Nat)}, (∀ f ∈ F, Cyc S f) → (∀ g ∈ G, Cyc S g) →
    F.flatten.Nodup → F.flatten.Perm G.flatten → F.length = G.length
  | [], [], _, _, _, _ => rfl
  | [], [] :: _, _, hG, _, _ => (hG [] (by simp)).elim
  | [], (_ :: _) :: _, _, _, _, hp => by have := hp.length_eq; simp at this
  | [] :: _, _, hF, _, _, _ => (hF [] (by simp)).elim
  | (x :: xs) :: F, G, hF, hG, hn, hp => by
    have hf := hF (x :: xs) (by simp)
    have hx : x ∈ G.flatten := hp.mem_iff.mp (by simp)
    obtain ⟨g, hg, hxg⟩ := List.mem_flatten.mp hx
    have p1 := List.perm_cons_erase hg
    have p2 : G.flatten.Perm (g ++ (G.erase g).flatten) := by simpa using p1.flatten
    have hnG := hp.nodup_iff.mp hn
    have n1 : g.Nodup := (List.nodup_append.mp (p2.nodup_iff.mp hnG)).1
    rw [List.flatten_cons] at hn hp
    have n2 := List.nodup_append.mp hn
    have pfg : (x :: xs).Perm g := (List.perm_ext_iff_of_nodup n2.1 n1).mpr fun y =>
      ⟨hf.sub hS (hG g hg) (by simp) hxg y, (hG g hg).sub hS hf hxg (by simp) y⟩
    have p3 : F.flatten.Perm (G.erase g).flatten :=
      (List.perm_append_left_iff (x :: xs)).mp (hp.trans (p2.trans (pfg.symm.append_right _)))
    have := cycles_count hS (F := F) (G := G.erase g) (fun f h => hF f (List.mem_cons_of_mem _ h))
      (fun f h => hG f (List.mem_of_mem_erase h)) n2.2.1 p3
    have h2 := p1.length_eq
    simp only [List.length_cons] at h2 ⊢; omega

/-! ## Detours

`Sz` is the relation among the places that stay, `i` puts them among all places, and `det a` is the
way from `a` to the next of them. -/

variable {Sz : Nat → Nat → Prop} {i : Nat → Nat} {det : Nat → List Nat}

def filled (i : Nat → Nat) (det : Nat → List Nat) (g : List Nat) : List Nat := g.flatMap fun a => i a :: det a

theorem Walk.fill (h : ∀ a b, Sz a b → Walk S (i a) (det a) (i b)) : ∀ {g : List Nat} {z w : Nat}, Walk Sz z g w →
    Walk S (i z) (det z ++ filled i det g) (i w)
  | [], z, w, hg => by simpa [filled] using h z w hg
  | a :: g, z, w, hg => by
    have := hg.2.fill h
    simp only [filled, List.flatMap_cons, List.cons_append] at this ⊢
    exact walk_append.mpr ⟨h z a hg.1, this⟩

theorem Cyc.fill (h : ∀ a b, Sz a b → Walk S (i a) (det a) (i b)) : ∀ {g : List Nat}, Cyc Sz g → Cyc S (filled i det g)
  | [], hg => hg
  | _ :: _, hg => Walk.fill h hg

theorem walk_first (hS : Det S) {P : Nat → Prop} : ∀ {xs : List Nat} {s t : Nat} {ys : List Nat} {u : Nat},
    Walk S s xs t → (∀ x ∈ xs, ¬ P x) → Walk S s ys u → P u → P t →
    (ys = xs ∧ u = t) ∨ ∃ ys', ys = xs ++ t :: ys' ∧ Walk S t ys' u
  | [], s, t, [], u, h1, _, h3, _, _ => .inl ⟨rfl, hS s u t h3 h1⟩
  | [], s, t, y :: ys, u, h1, _, h3, _, _ => by
    have := hS s y t h3.1 h1; subst this
    exact .inr ⟨ys, rfl, h3.2⟩
  | x :: xs, s, t, [], u, h1, h2, h3, h4, _ => by
    have := hS s u x h3 h1.1; subst this
    exact absurd h4 (h2 u (by simp))
  | x :: xs, s, t, y :: ys, u, h1, h2, h3, h4, h5 => by
    have := hS s y x h3.1 h1.1; subst this
    rcases walk_first hS h1.2 (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) h3.2 h4 h5 with ⟨h, h'⟩ | ⟨ys', h, h'⟩
    · exact .inl ⟨by rw [h], h'⟩
    · exact .inr ⟨ys', by rw [h]; rfl, h'⟩

/-- `i` and `det` describe all walks from the places that stay (those with `D`) to one another. -/
structure Detours (S Sz : Nat → Nat → Prop) (D : Nat → Prop) (P : Nat → Prop) (i : Nat → Nat) (det : Nat → List Nat) : Prop where
  step : Det S
  walk : ∀ a b, Sz a b → Walk S (i a) (det a) (i b)
  inj : ∀ a b, i a = i b → a = b
  stay : ∀ a, P (i a)
  out : ∀ a, ∀ x ∈ det a, ¬ P x
  next : ∀ a, D a → ∃ b, D b ∧ Sz a b

theorem Detours.thin {D P : Nat → Prop} (H : Detours S Sz D P i det) : ∀ (n : Nat) {ys : List Nat} {z w : Nat},
    ys.length ≤ n → D z → Walk S (i z) ys (i w) → ∃ g, ys = det z ++ filled i det g ∧ Walk Sz z g w ∧ ∀ a ∈ g, D a := by
  intro n
  induction n with
  | zero =>
    intro ys z w hn hz h
    obtain ⟨b, hb, hzb⟩ := H.next z hz
    rcases walk_first H.step (H.walk z b hzb) (H.out z) h (H.stay w) (H.stay b) with ⟨h1, h2⟩ | ⟨ys', h1, _⟩
    · have := H.inj _ _ h2; subst this
      exact ⟨[], by simp [filled, h1], hzb, by simp⟩
    · rw [h1] at hn; simp at hn
  | succ n ih =>
    intro ys z w hn hz h
    obtain ⟨b, hb, hzb⟩ := H.next z hz
    rcases walk_first H.step (H.walk z b hzb) (H.out z) h (H.stay w) (H.stay b) with ⟨h1, h2⟩ | ⟨ys', h1, h2⟩
    · have := H.inj _ _ h2; subst this
      exact ⟨[], by simp [filled, h1], hzb, by simp⟩
    · obtain ⟨g, g1, g2, g3⟩ := ih (by rw [h1] at hn; simp at hn; omega) hb h2
      refine ⟨b :: g, ?_, ⟨hzb, g2⟩, fun a ha => ?_⟩
      · rw [h1, g1]; simp [filled]
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact hb
        · exact g3 a ha

theorem Detours.cyc {D P : Nat → Prop} (H : Detours S Sz D P i det) {f : List Nat} (hf : Cyc S f) {z : Nat} (hz : D z)
    (hm : i z ∈ f) : ∃ g, Cyc Sz g ∧ (filled i det g).Perm f ∧ ∀ a ∈ g, D a := by
  obtain ⟨as, bs, rfl⟩ := List.append_of_mem hm
  obtain ⟨g, h1, h2, h3⟩ := H.thin _ (Nat.le_refl _) hz hf.turn
  refine ⟨z :: g, h2, ?_, fun a ha => ?_⟩
  · have : filled i det (z :: g) = i z :: (bs ++ as) := by rw [h1]; simp [filled]
    rw [this]
    exact (List.perm_append_comm (l₁ := i z :: bs) (l₂ := as))
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact hz
    · exact h3 a ha

end KnotCert
