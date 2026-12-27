import Witness

/-! The exact finite affine frontier for equal slot weights. -/
noncomputable section
namespace Priority
open Finset

def flat : Lottery := ⟨fun _ _ => 1,fun _ _ => 1,by simp,by simp⟩

variable (N : ℕ) (C : ℝ) (k p : ℕ)

theorem sum_flag : (∑ i ∈ range N, flag (i < k)) = (min N k : ℕ) := by
  classical
  have h : (range N).filter (fun i => i < k) = range (min N k) := by
    ext i
    simp [lt_min_iff]
  have he (i : ℕ) : flag (i < k) = if i < k then 1 else 0 := by split <;> simp_all [flag]
  simp only [he,sum_boole,h,card_range]

theorem mass_flat : size flat N = (N : ℝ)*(N+1) := by
  induction N with
  | zero => simp [size,tri]
  | succ N ih =>
    unfold size tri at *
    rw [sum_range_succ,ih]
    simp [flat]
    ring

def chart (n c r s : ℝ) := r*(s-r) - (c-1)/2*(s*(2*n-s+1)+r*(r+1))

def frontier := chart N C k N

theorem trim_test :
    test flat N C k p = test flat N C (min N k) (min N p) := by
  apply tri_congr
  intro i j hij hj
  simp [row,lt_min_iff,hj,show i < N by omega]

theorem column :
    (∑ i ∈ range (N+1), row flat C k p i N) =
      (if N < p then ((min (N+1) k : ℕ) : ℝ) else (0 : ℝ)) +
      (1-C)*(min (N+1) p : ℕ) - C*(N+1)*flag (N < k) := by
  have he : (∑ i ∈ range (N+1), flag (i < k ∧ N < p)) =
      if N < p then ((min (N+1) k : ℕ) : ℝ) else (0 : ℝ) := by
    split
    · rename_i h
      simp only [h,and_true,sum_flag]
    · rename_i h
      simp [h,flag]
  simp only [row,flat,one_mul,sum_add_distrib,sum_sub_distrib,← mul_sum,he,sum_flag,
    sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring

theorem test_chart (hkp : k ≤ p) (hp : p ≤ N) : test flat N C k p = chart N C k p := by
  induction N generalizing k p with
  | zero =>
    have hk : k = 0 := by omega
    have he : p = 0 := by omega
    simp [test,tri,chart,hk,he]
  | succ N ih =>
    rw [show test flat (N+1) C k p =
      test flat N C k p + (∑ i ∈ range (N+1), row flat C k p i N) from
      sum_range_succ _ _,column,trim_test N,
      ih _ _ (min_le_min_left _ hkp) (min_le_left _ _),
      min_eq_right hp,min_eq_right (by omega : k ≤ N+1)]
    by_cases h : p ≤ N
    · rw [min_eq_right h,min_eq_right (by omega : k ≤ N),
        flag_no (by omega : ¬N < k),ite_eq_right (by omega)]
      unfold chart
      push_cast
      ring
    · have ep : p = N+1 := by omega
      subst p
      rw [min_eq_left (by omega : N ≤ N+1),ite_eq_left (by omega)]
      by_cases h' : k ≤ N
      · rw [min_eq_right h',flag_no (by omega : ¬N < k)]
        unfold chart
        push_cast
        ring
      · have ek : k = N+1 := by omega
        subst k
        rw [min_eq_left (by omega : N ≤ N+1),flag_yes (by omega)]
        unfold chart
        push_cast
        ring

theorem last_test (hk : k ≤ N) : test flat N C k (N+1) = frontier N C k := by
  rw [trim_test,min_eq_left (by omega : N ≤ N+1),min_eq_right hk]
  exact test_chart _ _ _ _ hk le_rfl

theorem chart_bound {n c r s z : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ n)
    (hc : 1 ≤ c) (hz : 0 ≤ z) (h : chart n c r n ≤ z) :
    chart n c r s ≤ z := by
  rcases hs.eq_or_lt with rfl|hlt
  · exact h
  have h0 : chart n c r r ≤ 0 := by
    unfold chart
    have h1 := mul_nonneg hr (show 0 ≤ 2*n-r+1 by linarith)
    have h2 := mul_nonneg hr (show 0 ≤ r+1 by linarith)
    rw [sub_self,mul_zero]
    exact sub_nonpos.mpr (mul_nonneg (by linarith) (add_nonneg h1 h2))
  have h1 := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hrs)
  have h2 := mul_le_mul_of_nonneg_left (h0.trans hz) (sub_nonneg.mpr hs)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hrs))
    (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (hrs.trans hs)))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hrs.trans_lt hlt))
  unfold chart at h1 h2 ⊢
  linarith only [h1,h2,h3]

theorem uniform_iff {z : ℝ} (hc : 1 ≤ C) (hz : 0 ≤ z) :
    Fair flat N C z ↔ ∀ r ≤ N, frontier N C r ≤ z := by
  rw [fair_iff _ _ (zero_le_one.trans hc) hz]
  constructor
  · intro h r hr
    rw [← last_test _ _ _ hr]
    exact h r _ hr le_rfl (by omega)
  · intro h r s hr _ hrs
    rw [trim_test,min_eq_right hr,test_chart _ _ _ _ (by omega) (by omega)]
    exact chart_bound (Nat.cast_nonneg _) (by exact_mod_cast (by omega : r ≤ min N s))
      (by exact_mod_cast (min_le_left N s)) hc hz (h r hr)

theorem additive_best (_hk : k ≤ N) :
    frontier N 1 k ≤ frontier N 1 (N/2) := by
  simp only [frontier,chart,sub_self,zero_div,zero_mul,sub_zero]
  have hm : (N : ℝ) ≤ 2*(↑(N/2) : ℝ)+1 := by exact_mod_cast (by omega : N ≤ 2*(N/2)+1)
  have hm' : 2*(↑(N/2) : ℝ) ≤ N := by exact_mod_cast (by omega : 2*(N/2) ≤ N)
  rcases le_or_gt k (N/2) with h|h
  · have he : (k : ℝ) ≤ ↑(N/2) := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ (N : ℝ)-k-↑(N/2) by linarith)]
  · have he : (↑(N/2) : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : N/2+1 ≤ k)
    nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - ↑(N/2) by linarith)
      (show 0 ≤ (k : ℝ)+↑(N/2)-N by linarith)]

theorem additive_iff {z : ℝ} (hz : 0 ≤ z) :
    Fair flat N 1 z ↔ (↑(N/2) : ℝ) * (N - ↑(N/2)) ≤ z := by
  rw [uniform_iff _ _ le_rfl hz]
  have he : frontier N 1 (N/2) = (↑(N/2) : ℝ) * (N - ↑(N/2)) := by simp [frontier,chart]
  rw [← he]
  exact ⟨fun h => h _ (by omega),fun h r hr => (additive_best _ _ hr).trans h⟩

def peak := (k = 0 ∨ (C+1)*(2*k-1) ≤ 2*N-(C-1)) ∧
  (k = N ∨ 2*N-(C-1) ≤ (C+1)*(2*k+1))

theorem peak_iff (hc : 1 ≤ C) (hk : k ≤ N) :
    peak N C k ↔ ∀ r ≤ N, frontier N C r ≤ frontier N C k := by
  constructor
  · intro hh r hr
    rcases lt_trichotomy k r with h|rfl|h
    · have hr' : (k : ℝ)+1 ≤ r := by exact_mod_cast (by omega : k+1 ≤ r)
      have hd := hh.2.resolve_left (by omega)
      have he := mul_nonneg (show 0 ≤ (r : ℝ)-k by linarith)
        (show 0 ≤ (C+1)*(r+k) - (2*N-(C-1)) by
          nlinarith [mul_nonneg (show 0 ≤ C+1 by linarith)
            (show 0 ≤ (r : ℝ)-k-1 by linarith)])
      unfold frontier chart
      linarith only [he]
    · exact le_rfl
    · have hr' : (r : ℝ)+1 ≤ k := by exact_mod_cast (by omega : r+1 ≤ k)
      have hd := hh.1.resolve_left (by omega)
      have he := mul_nonneg (show 0 ≤ (k : ℝ)-r by linarith)
        (show 0 ≤ (2*N-(C-1)) - (C+1)*(r+k) by
          nlinarith [mul_nonneg (show 0 ≤ C+1 by linarith)
            (show 0 ≤ (k : ℝ)-r-1 by linarith)])
      unfold frontier chart
      linarith only [he]
  · intro h
    constructor
    · by_cases h0 : k = 0
      · exact .inl h0
      right
      have he := h (k-1) (by omega)
      unfold frontier chart at he
      rw [Nat.cast_sub (by omega),Nat.cast_one] at he
      linarith only [he]
    · by_cases h0 : k = N
      · exact .inl h0
      right
      have he := h (k+1) (by omega)
      unfold frontier chart at he
      push_cast at he
      linarith only [he]

theorem peak_exists (hc : 1 ≤ C) : ∃ r ≤ N, peak N C r := by
  obtain ⟨r,hr,hm⟩ := exists_max_image (range (N+1)) (frontier N C) (by simp)
  have hs : r ≤ N := Nat.le_of_lt_succ (mem_range.mp hr)
  exact ⟨r,hs,(peak_iff N C r hc hs).mpr (fun s he => hm s (mem_range.mpr (by omega)))⟩

theorem peak_test {z : ℝ} (hc : 1 ≤ C) (hz : 0 ≤ z) (hk : k ≤ N) (hp : peak N C k) :
    Fair flat N C z ↔ frontier N C k ≤ z := by
  rw [uniform_iff _ _ hc hz]
  exact ⟨fun h => h k hk,fun h r hr => ((peak_iff N C k hc hk).mp hp r hr).trans h⟩

end Priority
