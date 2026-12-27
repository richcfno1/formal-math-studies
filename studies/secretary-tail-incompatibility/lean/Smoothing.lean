import Masks
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The reciprocal rank of a named winner is a probability generating
function integrated on the unit interval. We retain a quantitative cost
for discarding the blocker at the winner's own label. -/

noncomputable section
namespace Tail
open Finset Real

def ramp (r t : ℝ) := t+(1-t)*r
def flat (n : ℕ) (r : ℝ) := ∫ t : ℝ in 0..1, ramp r t ^ n

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {r t : ℝ}

def share (i : I) (S : Finset I) : ℝ := 1 / ((S.erase i).card + 1 : ℝ)

theorem card_pgf (f : Mask I) (i : I) (x : ℝ) :
    avg f (fun S => x^(S.erase i).card) = ∏ j ∈ univ.erase i, ramp (f.miss j) x := by
  have he (S : Finset I) : x^(S.erase i).card =
      ∏ j, if j ∈ S then (if j = i then 1 else x) else 1 := by
    have hs : S.erase i = univ.filter (fun j => j ∈ S ∧ j ≠ i) := by ext; simp [and_comm]
    rw [← prod_const,hs,prod_filter]
    apply prod_congr rfl
    intro j _
    by_cases h₁ : j ∈ S <;> by_cases h₂ : j = i <;> simp [h₁,h₂]
  simp_rw [he]
  rw [factor,← prod_erase_mul _ _ (mem_univ i)]
  simp only [ite_true,mul_one,sub_add_cancel]
  apply prod_congr rfl
  intro j hj
  rw [ite_eq_right (mem_erase.mp hj).1]
  unfold ramp
  ring

theorem integral_share (f : Mask I) (i : I) :
    avg f (share i) = ∫ t : ℝ in 0..1, ∏ j ∈ univ.erase i, ramp (f.miss j) t := by
  simp_rw [← card_pgf,avg]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro S _
    rw [intervalIntegral.integral_const_mul,integral_pow]
    simp [share]
  · intro S _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem ramp_ge (ht : t ∈ Set.Icc (0:ℝ) 1) (hr : r ≤ 1) : r ≤ ramp r t := by
  unfold ramp
  linarith [mul_nonneg ht.1 (sub_nonneg.mpr hr)]

theorem ramp_tangent {x : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hr : 0 < r) (hr' : r ≤ 1) (hx : 0 < x) (hx' : x ≤ 1) :
    (1-t)*r*(log x-log r) ≤ ramp r t*(log (ramp x t) - log (ramp r t)) := by
  have h1 := sub_nonneg.mpr ht.2
  have hx0 := hx.trans_le (ramp_ge ht hx')
  have hr0 := hr.trans_le (ramp_ge ht hr')
  have ha := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (mul_pos hx hr0) (mul_pos hr hx0))) (mul_nonneg h1 hr.le)
  have hb := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hr0 hx0)) ht.1
  rw [log_div (mul_pos hx hr0).ne' (mul_pos hr hx0).ne',log_mul hx.ne' hr0.ne',
    log_mul hr.ne' hx0.ne'] at ha
  rw [log_div hr0.ne' hx0.ne'] at hb
  have he : (1-t)*r*(x*ramp r t/(r*ramp x t)-1)+t*(ramp r t/ramp x t-1)=0 := by
    field_simp
    unfold ramp
    ring
  have h := (add_le_add ha hb).trans_eq he
  unfold ramp at h ⊢
  linarith only [h]

theorem smooth_point (f : Mask I) (i : I) (hn : Fintype.card I = n+1)
    (hp : 0 < n) (hr : 0 < r) (hr' : r ≤ 1) (he : noneP f = r^n)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ramp r t^n + noneP f * (1-f.miss i) * (1-t) ≤
      ∏ j ∈ univ.erase i, ramp (f.miss j) t := by
  have hpos (j : I) : 0 < f.miss j := by
    by_contra! h
    have hz : noneP f = 0 := prod_eq_zero (mem_univ j) (le_antisymm h (f.lo j))
    exact (pow_pos hr n).ne (hz.symm.trans he)
  let R := univ.erase i
  have hc : R.card = n := by simp [R,card_erase_of_mem,hn]
  let A := ramp r t
  let P := ∏ j ∈ R, ramp (f.miss j) t
  have hA : 0 < A := hr.trans_le (ramp_ge ht hr')
  have hP : 0 < P := prod_pos fun j _ => (hpos j).trans_le (ramp_ge ht (f.hi j))
  have h := sum_le_sum (s := R) fun j _ => ramp_tangent ht hr hr' (hpos j) (f.hi j)
  rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,
    ← log_prod (fun j _ => (hpos j).ne'),← log_prod (fun j _ =>
      ((hpos j).trans_le (ramp_ge ht (f.hi j))).ne'),sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,hc,← log_pow,← log_pow,← he] at h
  have hf : log (noneP f) = log (∏ j ∈ R, f.miss j) + log (f.miss i) := by
    rw [← log_mul (prod_pos fun j _ => hpos j).ne' (hpos i).ne',prod_erase_mul _ _ (mem_univ i)]
    rfl
  rw [hf] at h
  have hl := log_le_sub_one_of_pos (div_pos hP (pow_pos hA n))
  rw [log_div hP.ne' (pow_pos hA n).ne'] at hl
  have h' : (1-t)*r*(1-f.miss i) ≤ A*(P/A^n-1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hl hA.le)
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sub_nonneg.mpr ht.2) hr.le)
    linarith [log_le_sub_one_of_pos (hpos i)]
  have hu := mul_le_mul_of_nonneg_right h' (pow_pos hA (n-1)).le
  have ha : A * A^(n-1) = A^n := by rw [← pow_succ',Nat.sub_add_cancel hp]
  rw [mul_right_comm A,ha,mul_sub (A^n),mul_div_cancel₀ _ (pow_pos hA n).ne',mul_one] at hu
  have hs : r^n ≤ r*A^(n-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp,pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (ramp_ge ht hr') _) hr.le
  rw [he]
  change A^n + _ ≤ P
  linarith only [hu,mul_le_mul_of_nonneg_right hs (mul_nonneg
    (sub_nonneg.mpr (f.hi i)) (sub_nonneg.mpr ht.2))]


theorem smooth (f : Mask I) (i : I) (hn : Fintype.card I = n+1)
    (hp : 0 < n) (hr : 0 < r) (hr' : r ≤ 1) (he : noneP f = r^n) :
    flat n r + noneP f * (1-f.miss i) / 2 ≤ avg f (share i) := by
  rw [flat,integral_share]
  have h : noneP f * (1-f.miss i) / 2 = ∫ t : ℝ in 0..1, noneP f*(1-f.miss i)*(1-t) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub]
    · rw [intervalIntegral.integral_const,integral_id]
      simp
      ring
    · exact continuous_const.intervalIntegrable _ _
    · exact continuous_id.intervalIntegrable _ _
  rw [h,← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_mono_on zero_le_one
    · exact Continuous.intervalIntegrable (by unfold ramp; fun_prop) _ _
    · exact Continuous.intervalIntegrable (continuous_finsetProd _ (by intro _ _; unfold ramp; fun_prop)) _ _
    · exact fun _ ht => smooth_point f i hn hp hr hr' he ht
  · exact Continuous.intervalIntegrable (by unfold ramp; fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem flat_formula (n : ℕ) (hr : r < 1) :
    flat n r = (1-r^(n+1)) / (((n:ℝ)+1)*(1-r)) := by
  have he : (fun t => ramp r t ^ n) = fun t => ((1-r)*t + r)^n := by ext; unfold ramp; ring
  rw [flat,he,intervalIntegral.integral_comp_mul_add (fun t => t^n) (sub_pos.mpr hr).ne' r,
    smul_eq_mul,integral_pow]
  simp only [mul_one,sub_add_cancel,one_pow,mul_zero,zero_add]
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem flat_one (n : ℕ) : flat n 1 = 1 := by simp [flat,ramp]

def limit (b : ℝ) := (1-b)/(-log b)

theorem limit_bounds (hp : 0 < n) (hr : 0 < r) (hr' : r < 1) :
    limit (r^n) ≤ flat n r ∧ flat n r ≤ limit (r^n) + 1/((n:ℝ)+1) := by
  have hb := pow_pos hr n
  have hb' : r^n < 1 := pow_lt_one₀ hr.le hr' hp.ne'
  have hx := log_neg hb hb'
  have hn : 0 < (n:ℝ) := by positivity
  constructor
  · have he : limit (r^n) = ∫ t : ℝ in 0..1, exp ((1-t)*log (r^n)) := by
      rw [intervalIntegral.integral_comp_sub_left (fun t => exp (t*log (r^n))) 1]
      simp only [sub_self,sub_zero,mul_comm _ (log _)]
      rw [intervalIntegral.integral_comp_mul_left exp hx.ne,integral_exp]
      simp only [mul_zero,mul_one,exp_zero,exp_log hb,smul_eq_mul,limit]
      ring
    rw [he,flat]
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by unfold ramp; fun_prop) _ _
    · intro t ht
      have h := ramp_tangent ht (r := 1) zero_lt_one le_rfl hr hr'.le
      rw [show ramp 1 t = 1 by unfold ramp;ring,log_one,mul_one,sub_zero,sub_zero,one_mul] at h
      rw [← log_le_log_iff (exp_pos _) (pow_pos (hr.trans_le (ramp_ge ht hr'.le)) n),
        log_exp,log_pow,log_pow]
      linarith only [mul_le_mul_of_nonneg_left h hn.le]
  · have he := log_le_sub_one_of_pos (inv_pos.mpr hr)
    rw [log_inv] at he
    have hl : -log (r^n)*r ≤ (n:ℝ)*(1-r) := by
      rw [log_pow]
      have h' := mul_le_mul_of_nonneg_right he hr.le
      rw [sub_mul,inv_mul_cancel₀ hr.ne',one_mul] at h'
      linarith only [mul_le_mul_of_nonneg_left h' hn.le]
    have e : flat n r - 1/((n:ℝ)+1) = (1-r^n)*r / (((n:ℝ)+1)*(1-r)) := by
      rw [flat_formula n hr',pow_succ]
      have hh := sub_pos.mpr hr'
      field_simp
      ring
    rw [← sub_le_iff_le_add,e,limit,div_le_div_iff₀ (by have := sub_pos.mpr hr';positivity)
      (neg_pos.mpr hx)]
    linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hb'.le),
      mul_nonneg (sub_nonneg.mpr hb'.le) (sub_nonneg.mpr hr'.le)]

end Tail
