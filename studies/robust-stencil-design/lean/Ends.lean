import Pinch

/-! The adversary must compress both ends. Optimal nominal designs use full span. -/

noncomputable section
namespace Stencil

variable {I : Type*} [LinearOrder I] {q L : ℝ} {x m : Nodes I} {h a : I}

theorem set_jitter (hm : m ∈ Jitter q) (a : I) {r : ℝ} (hl : q ≤ r) (hu : r ≤ 1) :
    Function.update m a r ∈ Jitter q := by
  constructor
  · intro j
    change q ≤ Function.update m a r j
    by_cases hj : j = a
    · rwa [hj,Function.update_self]
    rw [Function.update_of_ne hj]
    exact hm.1 j
  intro j
  change Function.update m a r j ≤ 1
  by_cases hj : j = a
  · rwa [hj,Function.update_self]
  rw [Function.update_of_ne hj]
  exact hm.2 j

theorem set_right (hq : RangeOK q) (hx : x ∈ Design q L h)
    (hne : h ≠ a) (ha : ∀ j, j ≤ a) : Function.update x a 1 ∈ Design q L h := by
  refine ⟨by rw [Function.update_of_ne hne,hx.1],?_,?_⟩
  · intro i
    by_cases hi : i = a
    · rw [hi,Function.update_self]
      exact ⟨(hx.2.1 a).1.trans (hx.2.1 a).2,le_rfl⟩
    rw [Function.update_of_ne hi]
    exact hx.2.1 i
  intro i j hij
  rw [Function.update_of_ne (hij.trans_le (ha j)).ne]
  by_cases hj : j = a
  · rw [hj,Function.update_self]
    subst j
    exact (hx.2.2 i a hij).trans_le
      (mul_le_mul_of_nonneg_left (hx.2.1 a).2 hq.1.le)
  rw [Function.update_of_ne hj]
  exact hx.2.2 i j hij

variable [Fintype I] [Nontrivial I] {k : ℕ}

theorem endpoints (hq : RangeOK q) (hL : 0 < L) (hx : x ∈ Design q L h)
    (hk : k < Fintype.card I) (hm : m ∈ Jitter q)
    (he : worst k q x ≤ cost k (realize x m)) (hh : ∀ i, h ≤ i) (ha : ∀ i, i ≤ a) :
    m h = 1 ∧ m a = q := by
  have hg := physical hq hL hx hm
  have hc (z : Nodes I) (hz : z ∈ Jitter q) : cost k (realize x z) ≤ cost k (realize x m) :=
    (all_realizations hq hL hx hk hz).trans he
  constructor
  · by_contra hn
    have hz := set_jitter hm h hq.2 le_rfl
    apply (hc _ hz).not_gt
    apply pinch_strict hg (physical hq hL hx hz) (a := h) _ hk
    refine ⟨fun j hj => by rw [realize,realize,Function.update_of_ne hj],Or.inl ⟨hh,?_⟩⟩
    rw [realize,realize,Function.update_self]
    exact mul_lt_mul_of_pos_right (lt_of_le_of_ne (hm.2 h) hn) (hL.trans_le (hx.2.1 h).1)
  by_contra hn
  have hz := set_jitter hm a le_rfl hq.2
  apply (hc _ hz).not_gt
  apply pinch_strict hg (physical hq hL hx hz) (a := a) _ hk
  refine ⟨fun j hj => by rw [realize,realize,Function.update_of_ne hj],Or.inr ⟨ha,?_⟩⟩
  rw [realize,realize,Function.update_self]
  exact mul_lt_mul_of_pos_right (lt_of_le_of_ne (hm.1 a) (Ne.symm hn)) (hL.trans_le (hx.2.1 a).1)

theorem full_span (hq : RangeOK q) (hL : 0 < L) (hx : Optimal k q L h x)
    (hk : k < Fintype.card I) (hne : h ≠ a) (ha : ∀ i, i ≤ a) :
    x a = 1 := by
  by_contra hn
  let y := Function.update x a 1
  have hy : y ∈ Design q L h := set_right hq hx.1 hne ha
  obtain ⟨e,he⟩ := choose_corner k q y
  have hm := corner_mem hq e
  have hh : Pinch (realize y (corner q e)) (realize x (corner q e)) a := by
    unfold y
    refine ⟨fun j hj => by rw [realize,realize,Function.update_of_ne hj],Or.inr ⟨ha,?_⟩⟩
    rw [realize,realize,Function.update_self]
    exact mul_lt_mul_of_pos_left (lt_of_le_of_ne (hx.1.2.1 a).2 hn) (hq.1.trans_le (hm.1 a))
  have hs := pinch_strict (physical hq hL hy hm) (physical hq hL hx.1 hm) hh hk
  exact (hx.2 _ hy).not_gt (he.trans_lt (hs.trans_le (corner_cost _ _ _ _)))

end Stencil
