import Product

noncomputable section
namespace ConeCount
open Finset


open Real Filter

variable {t n : ℕ}

def slopeWeight (t : ℕ) (i : Fin n) (j : Fin (n+1)) : ℝ :=
  exp (-(((i.val:ℝ)+1)^2/(t:ℝ)^2)*j.val)

theorem sc_prod (ht : 0 < t) (u : t ≤ n) :
    ∑ f : Fin n → Fin (n+1), ∏ i : Fin n, slopeWeight t i (f i) ≤ exp (5*t) := by
  rw [← Fintype.prod_sum]
  apply le_trans _ (full_prod ht u)
  rw [← Fin.prod_univ_eq_prod_range]
  refine prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => (exp_pos _).le)) ?_
  intro i _
  let x := ((i.val:ℝ)+1)^2/(t:ℝ)^2
  have a : 0 < x := by unfold x; positivity
  change ∑ j : Fin (n+1), exp (-x*j.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun j => exp (-x*j))]
  apply (finite_geom a _).trans
  apply le_trans (sub_le_self _ (by positivity))
  unfold factor x
  rw [one_div,inv_div,div_pow]

theorem sc_bound (ht : 0 < t) (u : t ≤ n) :
    (sc n:ℝ) ≤ exp (2*n/(t:ℝ)^2 + 5*t) := by
  let _ := Fintype.ofFinite (Super n)
  let S := (univ : Finset (Super n)).image jumps
  let L := 2*n/(t:ℝ)^2
  have a : S.card = sc n := by
    rw [sc,Nat.card_eq_fintype_card,← card_univ]
    exact card_image_of_injective _ (jumps_inj n)
  rw [exp_add]
  calc
    _ = ∑ _s ∈ S, (1:ℝ) := by simp [a]
    _ ≤ ∑ s ∈ S, exp L * ∏ i, slopeWeight t i (s i) := by
      apply sum_le_sum
      intro s hs
      obtain ⟨p,_,rfl⟩ := mem_image.mp hs
      unfold slopeWeight
      rw [← exp_sum,← exp_add,one_le_exp_iff]
      have z : (∑ i : Fin n, ((i.val:ℝ)+1)^2 * ((jumps p i).val:ℝ)) ≤ 2*(n:ℝ) := by
        exact_mod_cast jump_weight p
      have h := div_le_div_of_nonneg_right z (sq_nonneg (t:ℝ))
      rw [div_eq_mul_inv,sum_mul] at h
      simp_rw [neg_mul,div_mul_eq_mul_div,div_eq_mul_inv]
      rw [sum_neg_distrib]
      exact sub_nonneg.mpr h
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos L).le
      apply le_trans _ (sc_prod ht u)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => prod_nonneg (fun _ _ => (exp_pos _).le))

theorem super_bound (h : 0 < n) : log (sc n) ≤ 12*(n:ℝ)^(1/3:ℝ) := by
  let x := (n:ℝ)^(1/3:ℝ)
  have z : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast h) (by norm_num)
  have w : x^3 = (n:ℝ) := by
    unfold x
    rw [← rpow_mul_natCast (by positivity : (0:ℝ) ≤ n),
      show (1/3:ℝ)*(↑(3:ℕ)) = 1 by norm_num,rpow_one]
  have m : x ≤ (n:ℝ) := by rw [← w]; nlinarith [sq_nonneg (x-1)]
  let t := ⌈x⌉₊
  have a : 0 < t := Nat.ceil_pos.mpr (by linarith)
  have b : t ≤ n := Nat.ceil_le.mpr m
  have c : (t:ℝ) ≤ 2*x := by linarith [show (t:ℝ)<x+1 from Nat.ceil_lt_add_one (by linarith)]
  have d : 2*n/(t:ℝ)^2 ≤ 2*x := by
    rw [div_le_iff₀ (by positivity),← w]
    have i : 0 < x := by linarith
    exact le_trans (le_of_eq (show 2*x^3=2*x*x^2 by ring))
      (by gcongr; exact Nat.le_ceil _)
  by_cases g : sc n = 0
  · rw [g,Nat.cast_zero,log_zero]
    positivity
  apply ((log_le_iff_le_exp (by positivity)).mpr (sc_bound a b)).trans
  change _ ≤ 12*x
  linarith

/-- Every fixed power of the super-concave count is eventually exceeded. -/
theorem separation (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, (sc n:ℝ)^C < (count n:ℝ) := by
  filter_upwards [eventually_ge_atTop 16,divergence.eventually (eventually_gt_atTop (12*C))]
    with n hn u
  have w := (positive hn).1
  have t : 0 < n := by omega
  have b := (lt_div_iff₀ (by positivity)).mp u
  by_cases h : sc n = 0
  · rw [h,Nat.cast_zero]
    rcases hc.eq_or_lt with e|e
    · rw [← e,rpow_zero]
      exact (Real.log_pos_iff (by positivity)).mp (positive hn).2
    rw [Real.zero_rpow e.ne']
    positivity
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity)]
  change _ < growth n
  nlinarith [mul_le_mul_of_nonneg_left (super_bound t) hc]

def Claim := ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, growth n ≤ C*(n:ℝ)^(1/3:ℝ)

theorem refuted : ¬Claim := by
  rintro ⟨C,h⟩
  obtain ⟨n,a,b,w⟩ := (h.and ((eventually_ge_atTop 16).and
    (divergence.eventually (eventually_gt_atTop C)))).exists
  have t : 0 < n := by omega
  exact a.not_gt ((lt_div_iff₀ (by positivity)).mp w)

end ConeCount
