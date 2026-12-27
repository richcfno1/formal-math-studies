import Perturb

/-! Any valuation ceiling, strict benefit from additional slots, and an exact example. -/
open Finset
noncomputable section
namespace Menu
variable {b V R : ℝ} {r w : ℕ → ℝ} {n k : ℕ}
variable {g : ℝ}

def root (V : ℝ) (n : ℕ) := Real.exp (Real.log V / n)

theorem root_props (hv : 1 < V) (hn : 0 < n) : 1 < root V n ∧ root V n ^ n = V := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold root
  refine ⟨Real.one_lt_exp_iff.mpr (div_pos (Real.log_pos hv) hn'), ?_⟩
  rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ hn'.ne',Real.exp_log (zero_lt_one.trans hv)]

theorem all_ceilings (hb : Mix b) (hv : 1 < V) (hn : 0 < n) :
    IsGreatest (Attainable n V b) (benchmark n b (root V n)) := by
  obtain ⟨hg,he⟩ := root_props hv hn
  have h := optimum hb hg hn
  rwa [he] at h

theorem split_factor (hb : Mix b) {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    factor b x * factor b y < factor b (x*y) := by
  have h := mul_pos (mul_pos (sub_pos.mpr hb.2) hb.1) (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy))
  unfold factor
  linarith only [h]

theorem more_slots (hb : Mix b) (hv : 1 < V) (hn : 0 < n) :
    benchmark n b (root V n) < benchmark (n+1) b (root V (n+1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨hg,he⟩ := root_props hv hn
  let g := root V (k+1)
  obtain ⟨hx,hx'⟩ := root_props hg (show 0 < 2 by decide)
  let x := root g 2
  let r : ℕ → ℝ
    | 0 => x
    | 1 => x
    | _+2 => g
  have hr : Ladder r := by rintro (_|_|i); exact hx; exact hx; exact hg
  have he' (j : ℕ) : price r (j+2) = g^(j+1) := by
    induction j with
    | zero =>
      rw [price_step,price_step,price_zero,one_mul,pow_one]
      exact (sq x).symm.trans hx'
    | succ j ih =>
      rw [price_step,ih,pow_succ]
      rfl
  have h' (j : ℕ) : scale b r (j+2) < factor b g^(j+1) := by
    induction j with
    | zero =>
      rw [scale_step,scale_step,show scale b r 0 = 1 by simp [scale],one_mul,pow_one]
      apply (split_factor hb hx hx).trans_eq
      exact congrArg (factor b) ((sq x).symm.trans hx')
    | succ j ih =>
      rw [scale_step,pow_succ]
      exact mul_lt_mul_of_pos_right ih (zero_lt_one.trans (factor_gt hb hg))
  have hbest := value_strict hb (scale_ge hb hr _) (h' k)
  have hw := weights_opt hb hr (Nat.succ_pos (k+1))
  rw [he' k,show g^(k+1) = V from he] at hw
  exact hbest.trans_le ((all_ceilings hb hv (Nat.succ_pos (k+1))).2 ⟨_,_,hw⟩)

theorem two_prices :
    IsGreatest (Attainable 2 4 (1/2)) (9/14) ∧
    weights (1/2) (9/14) (geometric 2) 0 = 6/7 ∧
    weights (1/2) (9/14) (geometric 2) 1 = 1/7 := by
  refine ⟨?_,?_,?_⟩
  · convert optimum (n := 2) (b := 1/2) (g := 2) (by constructor <;> norm_num)
      (by norm_num) (by decide) using 1 <;> norm_num [benchmark,value,factor]
  · norm_num [weights,scale_geometric,factor,geometric]
  norm_num [weights,scale_geometric,factor,geometric]

end Menu
