import Vertices

/-! A nodewise quadratic modulus that survives taking a worst realization. -/

noncomputable section
namespace Stencil

def penalty (q L s t : ℝ) : ℝ := (q*q*L)^2 * (s-t)^2 / 4

variable {I : Type*} [LinearOrder I] {q L : ℝ} {x y m : Nodes I} {h : I}

theorem cross_floor (hq : RangeOK q) (hL : 0 < L) (hx : x ∈ Design q L h)
    (hy : y ∈ Design q L h) (hm : m ∈ Jitter q) (j : I) :
    penalty q L (x j) (y j) ≤ 2*cross (realize x m) (realize y m) h j := by
  have := hq.1
  have hm' : q * q ≤ m h * m j :=
    mul_le_mul (hm.1 h) (hm.1 j) hq.1.le (hq.1.le.trans (hm.1 h))
  have hv := mul_le_mul_of_nonneg_right hm' hL.le
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ q*q*L) hv 2
  have ht := mul_le_mul_of_nonneg_right hs (sq_nonneg (x j-y j))
  unfold penalty cross realize
  rw [hx.1,hy.1]
  linarith only [ht]

theorem penalty_zero (q L t : ℝ) : penalty q L t t = 0 := by simp [penalty]

theorem penalty_pos (hq : RangeOK q) (hL : 0 < L) {s t : ℝ} (hne : s ≠ t) :
    0 < penalty q L s t := by
  have := hq.1
  have hh := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  unfold penalty
  positivity

variable [Fintype I]

theorem realized_modulus (hq : RangeOK q) (hL : 0 < L) (hh : ∀ i, h ≤ i)
    (hx : x ∈ Design q L h) (hy : y ∈ Design q L h) {k : ℕ} (hk : k < Fintype.card I)
    (hm : m ∈ Jitter q) (j : I) :
    2*cost k (realize (middle x y) m) + penalty q L (x j) (y j) ≤
      cost k (realize x m) + cost k (realize y m) := by
  rw [realize_middle hq hm]
  have ha := physical hq hL hx hm
  have hb := physical hq hL hy hm
  by_cases hj : h = j
  · subst j
    rw [hx.1,hy.1,penalty_zero,add_zero]
    unfold cost
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => row_middle ha hb i k
  apply le_trans _ (cost_gain ha hb hj k)
  apply add_le_add le_rfl
  apply le_trans (cross_floor hq hL hx hy hm j)
  exact le_mul_of_one_le_right (by unfold cross; positivity) (row_floor (gm_grid ha hb) hk hh)

theorem robust_modulus (hq : RangeOK q) (hL : 0 < L) (hh : ∀ i, h ≤ i)
    (hx : x ∈ Design q L h) (hy : y ∈ Design q L h) {k : ℕ} (hk : k < Fintype.card I)
    (j : I) :
    2*worst k q (middle x y) + penalty q L (x j) (y j) ≤ worst k q x + worst k q y := by
  obtain ⟨e,he⟩ := choose_corner k q (middle x y)
  rw [he]
  exact (realized_modulus hq hL hh hx hy hk (corner_mem hq e) j).trans
    (add_le_add (corner_cost _ _ _ _) (corner_cost _ _ _ _))

def Optimal (k : ℕ) (q L : ℝ) (h : I) (x : Nodes I) : Prop :=
  x ∈ Design q L h ∧ ∀ y ∈ Design q L h, worst k q x ≤ worst k q y

theorem growth (hq : RangeOK q) (hL : 0 < L) (hh : ∀ i, h ≤ i)
    {k : ℕ} (hk : k < Fintype.card I) (hx : Optimal k q L h x) (hy : y ∈ Design q L h)
    (j : I) : worst k q x + penalty q L (x j) (y j) ≤ worst k q y := by
  linarith only [hx.2 _ (midpoint_design hq hL hx.1 hy),robust_modulus hq hL hh hx.1 hy hk j]

theorem rigid (hq : RangeOK q) (hL : 0 < L) (hh : ∀ i, h ≤ i)
    {k : ℕ} (hk : k < Fintype.card I) (hx : Optimal k q L h x) (hy : Optimal k q L h y) :
    x = y := by
  funext j
  by_contra hn
  linarith only [hy.2 x hx.1,growth hq hL hh hk hx hy.1 j,penalty_pos hq hL hn]

end Stencil
