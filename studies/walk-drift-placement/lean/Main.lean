import Attainment

/-! Interlacing for all optimizers and quantitative strict convexity in the horizon. -/
noncomputable section
namespace Drift
open Finset

variable (D : Field) {K N M : ℕ} {x y : Plan}

theorem at_marker (hx : Layout K N x) (i : ℕ) (hi : 1 ≤ i) (hk : i ≤ K) :
    odds D x K (x i) = D.base * D.ratio i := by
  suffices h : ∀ k, i ≤ k → k ≤ K → odds D x k (x i) = D.base * D.ratio i from h K hk le_rfl
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro h ht
    rcases h.eq_or_lt with rfl|hlt
    · simp [odds]
    simp only [odds,ite_eq_right (hx.2.2 i _ hlt (by omega)).ne]
    exact ih (by omega) (by omega)

theorem background (x : Plan) (n : ℕ) (h : ∀ i, 1 ≤ i → i ≤ K → n ≠ x i) :
    odds D x K n = D.base := by
  induction K with
  | zero => rfl
  | succ k ih =>
    simp only [odds,ite_eq_right (h _ (by omega) le_rfl)]
    exact ih (fun i hi hk => h i hi (by omega))

theorem no_reverse (hs : Strict D) (hx : Best D K N x) (hy : Best D K M y) (hn : N < M)
    {i : ℕ} (hi : i ≤ K+1) : x i ≤ y i := by
  by_contra! h
  have hu := up_layout hy.1 hx.1 0
  have hv := down_layout hy.1 hx.1 0
  rw [ite_eq_right (by omega)] at hu hv
  have h1 := best_total D hy hu
  have h2 := best_total D hx hv
  have hl : i < K+1 := by
    by_contra! hh
    rw [show i = K+1 by omega,hx.1.2.1,hy.1.2.1] at h
    omega
  have hu' : up y x 0 i = y i + 1 := by simp [up,h]
  have ht : lengthAt y i (K+1) ≠ lengthAt (up y x 0) i (K+1) := by
    have := hy.1.2.2 i (K+1) hl le_rfl
    rw [lengthAt,lengthAt,hu',hu.2.1,← hy.1.2.1]
    omega
  have hh := shift_rigid D hs (transfers hy.1 hx.1 0) (add_le_add h1 h2) hl le_rfl ht
  have hx' := layout_bound hx.1 hi
  have hy' := layout_bound hy.1 hi
  unfold dist lengthAt at hh
  rw [hy.1.2.1,hx.1.2.1] at hh
  omega

theorem no_overshoot (hs : Strict D) (hx : Best D K N x) (hy : Best D K M y)
    (hn : N < M) {i : ℕ} (hi : i ≤ K+1) : y i ≤ x i + (M-N) := by
  by_contra! h
  have hu := up_layout hx.1 hy.1 (M-N)
  have hv := down_layout hx.1 hy.1 (M-N)
  rw [ite_eq_right (by omega)] at hu hv
  have h1 := best_total D hx hu
  have h2 := best_total D hy hv
  have hl : 0 < i := by
    by_contra! hh
    rw [show i = 0 by omega,hx.1.1,hy.1.1] at h
    omega
  have hu' : up x y (M-N) i = x i + 1 := by simp [up,h]
  have ht : lengthAt x 0 i ≠ lengthAt (up x y (M-N)) 0 i := by
    simp [lengthAt,hu',hx.1.1,hu.1]
  have hh := shift_rigid D hs (transfers hx.1 hy.1 (M-N)) (add_le_add h1 h2) hl hi ht
  simp only [dist,lengthAt,hx.1.1,hy.1.1,Nat.sub_zero] at hh
  omega

theorem interlacing (hs : Strict D) (hx : Best D K N x) (hy : Best D K M y) (hn : N < M) :
    ∀ i ≤ K+1, x i ≤ y i ∧ y i ≤ x i + (M-N) :=
  fun _ hi => ⟨no_reverse _ hs hx hy hn hi,no_overshoot _ hs hx hy hn hi⟩

/-- One optimum at one length reduces the next search to a single Boolean cube. -/
theorem extend_iff (hs : Strict D) (hx : Best D K N x) (hy : Layout K (N+1) y) :
    Best D K (N+1) y ↔ Unit K x y ∧
      ∀ z, Layout K (N+1) z → Unit K x z → traverse D y K (N+1) ≤ traverse D z K (N+1) := by
  have h (z : Plan) (hz : Best D K (N+1) z) : Unit K x z := by
    intro i hi
    have := interlacing _ hs hx hz (by omega) i hi
    omega
  constructor
  · intro hh
    exact ⟨h y hh,fun z hz _ => hh.2 z hz⟩
  · intro hh
    have hn : K < N+1 := by
      have he (i : ℕ) (hi : i ≤ K+1) : i ≤ x i := by
        induction i with
        | zero => omega
        | succ i ih =>
          have := hx.1.2.2 i (i+1) (by omega) hi
          have := ih (by omega)
          omega
      have := he (K+1) le_rfl
      rw [hx.1.2.1] at this
      omega
    obtain ⟨c,hc⟩ := existence D hn
    have hv := (mem_optima _).mp hc
    exact ⟨hy,fun z hz => (hh.2 _ hv.1 (h _ hv)).trans (hv.2 _ hz)⟩

theorem growth {u : Plan} (hx : Best D K N x) (hy : Best D K (N+2) y)
    (hu : Best D K (N+1) u) :
    (∏ i ∈ range K, D.ratio (i+1)) * (2 * D.base^(N+1)) ≤
      traverse D x K N + traverse D y K (N+2) - 2 * traverse D u K (N+1) := by
  have h1 := up_layout hx.1 hy.1 0
  have h2 := down_layout hx.1 hy.1 0
  rw [ite_eq_left (by omega)] at h1 h2
  rw [show N+2-1 = N+1 by omega] at h2
  have hh := shift_floor D (transfers hx.1 hy.1 0)
  simp only [lengthAt,hx.1.1,hy.1.1,hx.1.2.1,hy.1.2.1,h1.1,h1.2.1,h2.1,h2.2.1,
    Nat.sub_zero] at hh
  have he : pureTime D N + pureTime D (N+2) - (pureTime D (N+1) + pureTime D (N+1)) =
      2 * D.base^(N+1) := by
    rw [step_time D (N+1),step_time D N,slope_step]
    ring
  rw [he] at hh
  rw [representation _ hx.1,representation _ hy.1,representation _ hu.1]
  linarith only [hh,best_total D hu h1,best_total D hu h2]

theorem strict_growth (hs : Strict D) {u : Plan} (hx : Best D K N x)
    (hy : Best D K (N+2) y) (hu : Best D K (N+1) u) :
    traverse D u K (N+1) - traverse D x K N <
      traverse D y K (N+2) - traverse D u K (N+1) := by
  have hp := mul_pos (prod_pos (s := range K) fun i _ => (hs (i+1)).1)
    (mul_pos (by norm_num : (0:ℝ) < 2) (pow_pos D.pos (N+1)))
  linarith only [hp,growth D hx hy hu]

/-- Binary cut expression for one simultaneous unit translation. -/
def edgeCost (d : ℕ) (e : ℝ) :=
  slope D (d-1) * e + 2 * D.base^d * max 0 e

theorem edge_identity (d d' : ℕ) (hd : 0 < d) (hm : dist d d' ≤ 1) :
    pureTime D d' - pureTime D d = edgeCost D d ((d' : ℝ)-d) := by
  unfold dist at hm
  unfold edgeCost
  rcases lt_trichotomy d d' with h|he|h
  · have he : d' = d+1 := by omega
    rw [he,step_time,Nat.cast_succ,show (d:ℝ)+1-d = 1 by ring,max_eq_right zero_le_one]
    have h' := slope_step D (d-1)
    rw [Nat.sub_add_cancel hd] at h'
    rw [h']
    ring
  · simp [he]
  · have he : d = d'+1 := by omega
    rw [he,step_time,Nat.cast_succ,show (d':ℝ)-(d'+1) = -1 by ring,
      max_eq_left (by norm_num),Nat.add_sub_cancel]
    ring

def moves (x y : Plan) (i : ℕ) := (y i : ℝ) - x i

def cutCost (x y : Plan) (K : ℕ) :=
  blend D (fun i j => edgeCost D (lengthAt x i j) (moves x y j - moves x y i)) K (K+1)

theorem cut_identity (hx : Layout K N x) (hy : Layout K N y) (h : Unit K x y ∨ Unit K y x) :
    traverse D y K N - traverse D x K N = cutCost D x y K := by
  rw [representation _ hx,representation _ hy,total,total,← blend_sub]
  apply blend_congr D (Nat.lt_succ_self K)
  intro i j hi hj
  have h1 := hx.2.2 i j hi hj
  have h2 := hy.2.2 i j hi hj
  have hm : dist (lengthAt x i j) (lengthAt y i j) ≤ 1 := by
    unfold dist lengthAt
    rcases h with h|h <;> have := h i (by omega) <;> have := h j hj <;> omega
  rw [edge_identity D (lengthAt x i j) (lengthAt y i j) (Nat.sub_pos_of_lt h1) hm]
  unfold moves lengthAt
  rw [Nat.cast_sub h1.le,Nat.cast_sub h2.le]
  congr 1
  ring

theorem cut_criterion (hx : Layout K N x) :
    Best D K N x ↔ ∀ y, Layout K N y → (Unit K x y ∨ Unit K y x) → 0 ≤ cutCost D x y K := by
  rw [← local_iff]
  constructor
  · intro h y hy hu
    rw [← cut_identity D hx hy hu]
    exact sub_nonneg.mpr (h.2 _ hy hu)
  · intro h
    refine ⟨hx,fun y hy hu => ?_⟩
    rw [← sub_nonneg,cut_identity D hx hy hu]
    exact h y hy hu

end Drift
