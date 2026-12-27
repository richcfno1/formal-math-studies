import Mass

/-! Half-open intervals and the two stable matching orders. -/
namespace Marriage

open Finset

variable {V K : Type} [Fintype V] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

def Hits (a : V → ℕ) (x : V → K) (t : K) (j : V) : Prop :=
  pre a x j < t ∧ t ≤ pre a x j + x j

variable {a : V → ℕ} {x : V → K} {u t : K} {i j : V}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem endpoint (ha : Function.Injective a) (x : V → K) (i : V) :
    pre a x i + x i = ∑ k, if a k ≤ a i then x k else 0 := by
  classical
  have : x i = ∑ k, if k = i then x k else 0 := by simp
  rw [pre, this, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy (a k) (a i) with h|h|h
  · simp [h, h.le, show k ≠ i from fun e => h.ne (congrArg a e)]
  · simp [ha h]
  · simp [h.not_gt, h.not_ge, show k ≠ i from fun e => h.ne (congrArg a e.symm)]

theorem endpoints (ha : Function.Injective a) (hx : ∀ k, 0 ≤ x k) (h : ∑ k, x k = u) (i : V) :
    0 ≤ pre a x i ∧ pre a x i + x i ≤ u := by
  refine ⟨sum_nonneg fun k _ => ?_, ?_⟩
  · split
    · exact hx k
    · exact le_rfl
  rw [endpoint ha, ← h]
  exact sum_le_sum fun k _ => by split <;> first | exact le_rfl | exact hx k

theorem earlier (ha : Function.Injective a) (hx : ∀ k, 0 ≤ x k) (h : a i < a j) :
    pre a x i + x i ≤ pre a x j := by
  rw [endpoint ha, pre]
  refine sum_le_sum fun k _ => ?_
  by_cases hk : a k ≤ a i
  · simp [hk, hk.trans_lt h]
  · simp only [hk, ↓reduceIte]
    split
    · exact hx k
    · exact le_rfl

omit [IsStrictOrderedRing K] in
theorem hit_exists [Nonempty V] (ha : Function.Injective a) (hx : ∑ k, x k = u)
    (ht : 0 < t) (ht' : t ≤ u) : ∃ j, Hits a x t j := by
  classical
  obtain ⟨z, _, hz⟩ := exists_max_image univ a univ_nonempty
  have h : pre a x z + x z = u := by
    rw [endpoint ha, ← hx]
    exact sum_congr rfl fun k _ => ite_eq_left (hz k (mem_univ _))
  let S := univ.filter (fun j => t ≤ pre a x j + x j)
  obtain ⟨j, hj, hmin⟩ := exists_min_image S a
    ⟨z, mem_filter.mpr ⟨mem_univ _, ht'.trans_eq h.symm⟩⟩
  refine ⟨j, ?_, (mem_filter.mp hj).2⟩
  by_cases hpre : ∃ k, a k < a j
  · obtain ⟨k, hk⟩ := hpre
    obtain ⟨b, hb, hmax⟩ := exists_max_image (univ.filter fun c => a c < a j) a
      ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
    have lt := (mem_filter.mp hb).2
    have eq : pre a x j = pre a x b + x b := by
      rw [endpoint ha, pre]
      refine sum_congr rfl fun c _ => ?_
      have iff : a c < a j ↔ a c ≤ a b :=
        ⟨fun e => hmax c (mem_filter.mpr ⟨mem_univ _, e⟩), fun e => e.trans_lt lt⟩
      simp [iff]
    rw [eq]
    exact lt_of_not_ge fun e => lt.not_ge (hmin b (mem_filter.mpr ⟨mem_univ _, e⟩))
  have hn : ∀ k, ¬ a k < a j := fun k e => hpre ⟨k,e⟩
  simpa [pre, hn] using ht

theorem hit_unique (ha : Function.Injective a) (hx : ∀ k, 0 ≤ x k)
    (hi : Hits a x t i) (hj : Hits a x t j) : i = j := by
  rcases lt_trichotomy (a i) (a j) with e|e|e
  · exact False.elim (hj.1.not_ge (hi.2.trans (earlier ha hx e)))
  · exact ha e
  · exact False.elim (hi.1.not_ge (hj.2.trans (earlier ha hx e)))

def Slice (A : V → V → ℕ) (X : V → V → K) (t : K) (p : Equiv.Perm V) : Prop :=
  ∀ i, Hits (A i) (X i) t (p i)

variable {A B : V → V → ℕ} {X : V → V → K} {p : Equiv.Perm V}

theorem other_end (ha : Strict A) (hb : Strict B) (h : Fair A B X u)
    (hit : Hits (A i) (X i) t j) :
    pre (B j) (col X j) i ≤ u - t ∧ u - t < pre (B j) (col X j) i + X i j := by
  obtain ⟨hl, hr⟩ := hit
  have he := tight ha hb h (i := i) (j := j) (by linarith)
  constructor <;> linarith

theorem rounding (ha : Strict A) (hb : Strict B) (h : Fair A B X u)
    (ht : 0 < t) (ht' : t ≤ u) : ∃ p, Slice A X t p := by
  classical
  by_cases hv : Nonempty V
  · choose f hf using fun i => hit_exists (ha i) (h.2.1 i) ht ht'
    have inj : Function.Injective f := by
      intro a b eq
      have h₁ := other_end ha hb h (hf a)
      have h₂ := other_end ha hb h (hf b)
      rw [eq] at h₁
      have hx : ∀ k, 0 ≤ col X (f b) k := fun k => h.1 _ _
      rcases lt_trichotomy (B (f b) a) (B (f b) b) with e|e|e
      · exact False.elim (h₁.2.not_ge ((earlier (hb _) hx e).trans h₂.1))
      · exact hb _ e
      · exact False.elim (h₂.2.not_ge ((earlier (hb _) hx e).trans h₁.1))
    exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj), hf⟩
  exact ⟨Equiv.refl _, fun a => (hv ⟨a⟩).elim⟩

theorem slice_stable (ha : Strict A) (hb : Strict B) (h : Fair A B X u)
    (s : Slice A X t p) : Stable A B p := by
  intro a b
  by_contra! he
  have hr := (earlier (ha a) (h.1 a) he.1).trans_lt (s a).1
  have hc := other_end ha hb h (s (p.symm b))
  rw [p.apply_symm_apply] at hc
  have hpos : ∀ k, 0 ≤ col X b k := fun k => h.1 _ _
  have hl := (earlier (hb b) hpos he.2).trans hc.1
  have hs := h.2.2.2 a b
  unfold slack at hs
  unfold col at hl hs
  linarith [h.1 a b]

end Marriage
