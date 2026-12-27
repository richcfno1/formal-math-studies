import Samples

/-! Simultaneous finite and integer decomposition of stable assignments. -/
namespace Marriage

open Finset

variable {V K : Type} [Fintype V] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

variable {Ω : Type} {L R : Ω → V → V → ℕ} {o : Ω}
variable {X : V → V → K} {u : K}

noncomputable def cuts (A : V → V → ℕ) (X : V → V → K) (u : K) : Finset K :=
  insert u (univ.biUnion fun i =>
    univ.biUnion fun j => {pre (A i) (X i) j, pre (A i) (X i) j + X i j})

theorem cuts_bound {A B : V → V → ℕ} (ha : Strict A) (h : Fair A B X u) (hu : 0 ≤ u) :
    ∀ s ∈ cuts A X u, 0 ≤ s ∧ s ≤ u := by
  intro s hs
  simp only [cuts, mem_insert, mem_biUnion, mem_univ, true_and, mem_singleton] at hs
  rcases hs with rfl|⟨i,j,rfl|rfl⟩
  · exact ⟨hu,le_rfl⟩
  all_goals
    obtain ⟨h₁,h₂⟩ := endpoints (ha i) (h.1 i) (h.2.1 i) j
    constructor <;> linarith [h.1 i j]

-- Each term in a resolution is stable for every profile and is the
-- corresponding row quantile under every profile.
def Resolution (L R : Ω → V → V → ℕ) (X : V → V → K) (u : K)
    (G : Finset K) (w : K → K) (p : K → Equiv.Perm V) : Prop := by
  classical
  exact (∀ t ∈ G, 0 < t ∧ t ≤ u ∧ 0 < w t ∧ Common L R (p t) ∧ ∀ a, Slice (L a) X t (p t)) ∧
    ∑ t ∈ G, w t = u ∧ ∀ i j, ∑ t ∈ G, (if p t i = j then w t else 0) = X i j

theorem resolve (hs : Reports L R) (h : Feasible L R X u) (g : Linked L R o)
    {G : Finset K} {w : K → K} (hp : ∀ t ∈ G, 0 < t ∧ t ≤ u ∧ 0 < w t)
    (ht : ∀ s ∈ cuts (L o) X u, trace G w s = s) :
    ∃ p, Resolution L R X u G w p := by
  classical
  have hh : ∀ t, ∃ p, t ∈ G → Common L R p ∧ ∀ a, Slice (L a) X t p := by
    intro t
    by_cases e : t ∈ G
    · obtain ⟨p, hp'⟩ := simultaneous hs h g (hp t e).1 (hp t e).2.1
      exact ⟨p, fun _ => hp'⟩
    exact ⟨Equiv.refl _, fun l => (e l).elim⟩
  choose p hv using hh
  refine ⟨p, (fun t e => ⟨(hp t e).1, (hp t e).2.1, (hp t e).2.2, hv t e⟩), ?_, ?_⟩
  · refine Eq.trans ?_ (ht u (mem_insert_self ..))
    exact sum_congr rfl fun t e => (ite_eq_left (hp t e).2.1).symm
  intro i j
  let b := pre (L o i) (X i) j
  have h₁ := ht b (by simp [cuts, b]; right; exact ⟨i,j,Or.inl rfl⟩)
  have h₂ := ht (b + X i j) (by simp [cuts, b]; right; exact ⟨i,j,Or.inr rfl⟩)
  rw [show X i j = trace G w (b + X i j) - trace G w b by rw [h₂,h₁]; ring,
    trace, trace, ← sum_sub_distrib]
  refine sum_congr rfl fun t e => ?_
  have iff : p t i = j ↔ b < t ∧ t ≤ b + X i j := by
    constructor
    · intro eq
      have he := (hv t e).2 o i
      rw [eq] at he
      exact he
    exact fun l => hit_unique ((hs o).1 i) ((h o).1 i) ((hv t e).2 o i) l
  by_cases k : t ≤ b
  · have hl := k.trans (le_add_of_nonneg_right ((h o).1 i j))
    simp [iff, k, hl, k.not_gt]
  simp [iff, k, lt_of_not_ge k]

theorem decompose (hs : Reports L R) (h : Feasible L R X u) (g : Linked L R o)
    (hu : 0 ≤ u) : ∃ G w p, G ⊆ cuts (L o) X u ∧ Resolution L R X u G w p := by
  have hb := cuts_bound (hs o).1 (h o) hu
  obtain ⟨G, w, hg, hp, ht⟩ := sample _ (fun s he => (hb s he).1)
  obtain ⟨p,hp'⟩ := resolve hs h g (fun t e => ⟨(hp t e).1, (hb t (hg e)).2, (hp t e).2⟩) ht
  exact ⟨G, w, p, hg, hp'⟩

theorem integer_decompose {X : V → V → ℤ} {n : ℤ} (hs : Reports L R)
    (h : Feasible L R X n) (g : Linked L R o) (hn : 0 ≤ n) :
    ∃ p, Resolution L R X n (Ioc 0 n) (fun _ => 1) p := by
  have hb := cuts_bound (hs o).1 (h o) hn
  exact resolve hs h g (fun t he => ⟨(mem_Ioc.mp he).1, (mem_Ioc.mp he).2, by decide⟩)
    fun s he => unit_sample (hb s he).1 (hb s he).2

end Marriage
