import Obstruction

/-! Exact classification of the masks guaranteeing simultaneous decomposition. -/
namespace Marriage

open Finset

variable {V K : Type} [Fintype V] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

open scoped Classical

variable {M : V → V → Prop} {A B C D : V → V → ℕ} {X : V → V → K} {w : K}

def Fits (M : V → V → Prop) (A B C D : V → V → ℕ) : Prop :=
  Strict A ∧ Strict B ∧ Strict C ∧ Strict D ∧ ∀ i j, Mutual A B C D i j → M i j

def Spares (M : V → V → Prop) : Prop :=
  ∃ a b, a ≠ b ∧ (∀ j, ¬M a j) ∧ (∀ j, ¬M b j)

def UnsafePoint (A B C D : V → V → ℕ) (X : V → V → K) : Prop :=
  ∀ p : Equiv.Perm V, (∀ i, X i (p i) ≠ 0) → Stable A B p → Stable C D p → False

def select (x y : V → V → ℕ) (b : Bool) : V → V → ℕ := if b then y else x

omit [IsStrictOrderedRing K] in
theorem two {u : K} (ha : Fits M A B C D) (hf : Forest M)
    (hx : Fair A B X u) (hy : Fair C D X u) :
    Reports (select A C) (select B D) ∧ Linked (select A C) (select B D) false ∧
      Feasible (select A C) (select B D) X u := by
  obtain ⟨a,b,c,d,hm⟩ := ha
  refine ⟨?_, ?_, ?_⟩
  · intro e
    cases e
    · exact ⟨a,b⟩
    exact ⟨c,d⟩
  · intro S h k e
    cases e
    · exact h
    exact k false true h (forest_mono hf hm)
  intro e
  cases e
  · exact hx
  exact hy

theorem sharp (hs : Spares M) (hf : ¬ Forest M) (hw : 0 ≤ w) :
    ∃ A B C D X, Fits M A B C D ∧ Fair A B X (w+w) ∧ Fair C D X (w+w) ∧
      UnsafePoint A B C D X ∧ ∀ i j, X i j = 0 ∨ X i j = w ∨ X i j = w+w := by
  obtain ⟨a,b,hab,ea,eb⟩ := hs
  unfold Forest at hf
  push Not at hf
  obtain ⟨p,q,allowed,ne⟩ := hf
  have ha : p a = q a := by by_contra e; exact ea _ (allowed a e).1
  have hb : p b = q b := by by_contra e; exact eb _ (allowed b e).1
  have dif : ∃ i, p i ≠ q i := by
    by_contra! e
    exact ne (Equiv.ext e)
  obtain ⟨i,hi⟩ := dif
  refine ⟨worker p q a b (p i), firm p q a b i, worker q p a b (p i), firm q p a b i,
    pair p (twist q a b) w, ⟨strict_left _ _ _,strict_left _ _ _,strict_left _ _ _, strict_left _ _ _,
      mask_bound ha hb allowed i (p i)⟩, ?_, ?_, ?_, ?_⟩
  · exact mixture (strict_left _ _ _) (strict_left _ _ _) (poles ..).1 (poles ..).2 hw
  · rw [atom_exchange ha hb]
    exact mixture (strict_left _ _ _) (strict_left _ _ _) (poles ..).1 (poles ..).2 hw
  · exact fun _ h => obstruction ha hb hi hab h
  intro r j
  unfold pair atom
  split_ifs <;> simp

-- Arbitrary nonnegative finite sums of common stable permutations, with no
-- ordering or quantile requirement.
def Expansion (A B C D : V → V → ℕ) (X : V → V → K) (u : K) : Prop :=
  ∃ (G : Finset K) (f : K → K) (p : K → Equiv.Perm V),
    (∀ t ∈ G, 0 ≤ f t ∧ Stable A B (p t) ∧ Stable C D (p t)) ∧
    ∑ t ∈ G, f t = u ∧ ∀ i j, ∑ t ∈ G, atom (p t) (f t) i j = X i j

omit [Fintype V] in
theorem supported {u : K} (hu : 0 < u) (h : Expansion A B C D X u) :
    ¬ UnsafePoint A B C D X := by
  obtain ⟨G,f,p,hp,e,hx⟩ := h
  have pos : ∃ t ∈ G, 0 < f t := by
    by_contra! le
    exact hu.not_ge (e ▸ sum_nonpos le)
  obtain ⟨t,ht,pt⟩ := pos
  intro no
  refine no (p t) (fun i => ?_) (hp t ht).2.1 (hp t ht).2.2
  rw [← hx]
  have hp' : ∀ s ∈ G, 0 ≤ atom (p s) (f s) i (p t i) := by
    intro s he
    unfold atom
    split
    · exact (hp s he).1
    exact le_rfl
  have lower := single_le_sum hp' ht
  simp [atom] at lower
  exact (pt.trans_le lower).ne'

theorem mask_iff (hs : Spares M) (hw : 0 < w) :
    Forest M ↔ ∀ A B C D X, Fits M A B C D →
      Fair A B X (w+w) → Fair C D X (w+w) → Expansion A B C D X (w+w) := by
  constructor
  · intro f A B C D X h hx hy
    obtain ⟨hr,hg,hf⟩ := two h f hx hy
    obtain ⟨G,v,p,_,hp,tot,eq⟩ := decompose hr hf hg (add_nonneg hw.le hw.le)
    exact ⟨G,v,p,fun t e => ⟨(hp t e).2.2.1.le, (hp t e).2.2.2.1 false,
      (hp t e).2.2.2.1 true⟩, tot, eq⟩
  intro all
  by_contra nf
  obtain ⟨A,B,C,D,X,fit,hx,hy,no,_⟩ := sharp hs nf hw.le
  exact supported (add_pos hw hw) (all A B C D X fit hx hy) no

end Marriage
