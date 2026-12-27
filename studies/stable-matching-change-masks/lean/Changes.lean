import Quantile

/-! Detect simultaneous movements at individual edges. -/
namespace Marriage

open Finset

variable {V K : Type} [Fintype V] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

def Moves (a c : V → ℕ) (j : V) : Prop :=
  ¬ ∀ k, a k < a j ↔ c k < c j

def Mutual (A B C D : V → V → ℕ) (i j : V) : Prop :=
  Moves (A i) (C i) j ∧ Moves (B j) (D j) i

-- Two different perfect matchings coincide off a union of alternating cycles.
def Forest (M : V → V → Prop) : Prop :=
  ∀ p q : Equiv.Perm V, (∀ i, p i ≠ q i → M i (p i) ∧ M i (q i)) → p = q

def Thin (A B C D : V → V → ℕ) : Prop := Forest (Mutual A B C D)

omit [Fintype V] in
theorem forest_mono {M N : V → V → Prop} (h : Forest M) (sub : ∀ i j, N i j → M i j) :
    Forest N := by
  intro p q hc
  exact h p q fun i hd => ⟨sub i _ (hc i hd).1, sub i _ (hc i hd).2⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem unchanged {a c : V → ℕ} {j : V} (h : ∀ k, a k < a j ↔ c k < c j) (x : V → K) :
    pre a x j = pre c x j := by
  exact sum_congr rfl fun k _ => by simp [h k]

variable {A B C D : V → V → ℕ} {p q : Equiv.Perm V} {X : V → V → K} {u t : K}

theorem change_at (ha : Strict A) (hb : Strict B) (hc : Strict C) (hd : Strict D)
    (h : Fair A B X u) (k : Fair C D X u) (s : Slice A X t p) (z : Slice C X t q)
    {i : V} (e : p i ≠ q i) : Mutual A B C D i (p i) := by
  constructor
  · intro hn
    have ht := s i
    unfold Hits at ht
    rw [unchanged hn] at ht
    exact e (hit_unique (hc i) (k.1 i) ht (z i))
  intro hn
  let j := p i
  let b := q.symm j
  have ne : i ≠ b := by
    intro eq
    exact e (show q i = j from (congrArg q eq).trans (q.apply_symm_apply j)).symm
  have hl := other_end ha hb h (s i)
  rw [unchanged hn] at hl
  have hr := other_end hc hd k (z (q.symm j))
  rw [q.apply_symm_apply] at hr
  have hx : ∀ a, 0 ≤ col X j a := fun a => h.1 _ _
  rcases lt_trichotomy (D j i) (D j b) with he|he|he
  · exact (hl.2.not_ge ((earlier (hd j) hx he).trans hr.1))
  · exact ne (hd j he)
  · exact (hr.2.not_ge ((earlier (hd j) hx he).trans hl.1))

theorem synchronize (ha : Strict A) (hb : Strict B) (hc : Strict C) (hd : Strict D)
    (h : Fair A B X u) (k : Fair C D X u) (s : Slice A X t p) (z : Slice C X t q)
    (hm : Thin A B C D) : p = q := by
  refine hm p q fun i e => ⟨change_at ha hb hc hd h k s z e, ?_⟩
  obtain ⟨hl, hr⟩ := change_at hc hd ha hb k h z s (Ne.symm e)
  exact ⟨fun f => hl (fun j => (f j).symm), fun f => hr (fun j => (f j).symm)⟩

variable {Ω : Type} (L R : Ω → V → V → ℕ) (o : Ω)

-- Induction principle for reachability along thin comparisons.
def Linked : Prop :=
  ∀ S : Ω → Prop, S o → (∀ a b, S a → Thin (L a) (R a) (L b) (R b) → S b) → ∀ a, S a

def Reports : Prop := ∀ a, Strict (L a) ∧ Strict (R a)

def Common (p : Equiv.Perm V) : Prop := ∀ a, Stable (L a) (R a) p

def Feasible (X : V → V → K) (u : K) : Prop := ∀ a, Fair (L a) (R a) X u

variable {L R o}

theorem simultaneous (hs : Reports L R) (h : Feasible L R X u) (g : Linked L R o)
    (ht : 0 < t) (ht' : t ≤ u) :
    ∃ p, Common L R p ∧ ∀ a, Slice (L a) X t p := by
  obtain ⟨p, hp⟩ := rounding (hs o).1 (hs o).2 (h o) ht ht'
  have all : ∀ a, Slice (L a) X t p := by
    refine g (fun a => Slice (L a) X t p) hp fun a b e thin => ?_
    obtain ⟨q, hq⟩ := rounding (hs b).1 (hs b).2 (h b) ht ht'
    rw [synchronize (hs a).1 (hs a).2 (hs b).1 (hs b).2 (h a) (h b) e hq thin]
    exact hq
  exact ⟨p, fun a => slice_stable (hs a).1 (hs a).2 (h a) (all a), all⟩

end Marriage
