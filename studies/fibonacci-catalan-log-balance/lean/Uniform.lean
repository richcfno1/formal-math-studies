import Sharp
import KowitzZhao

namespace CF
noncomputable section
open scoped goldenRatio

theorem suppress3 (n : ℕ) (hn : 50 ≤ n) :
    (n:ℝ)^5 * (7/2 : ℝ)^n ≤ (11/2 : ℝ)^n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    have nt : (50:ℝ) ≤ n := by exact_mod_cast h
    have k : (n:ℝ)+1 ≤ 21/20*(n:ℝ) := by linarith
    push_cast
    rw [pow_succ _ n,pow_succ _ n]
    calc
      _ ≤ (21/20*(n:ℝ))^5 * ((7/2)^n * (7/2)) := by gcongr
      _ = ((n:ℝ)^5 * (7/2)^n) * ((21/20)^5*(7/2)) := by ring
      _ ≤ _ := mul_le_mul ih (by norm_num) (by positivity) (by positivity)

theorem remainder3 {x y : ℝ} (hx : ShiftRange x) (hy : SmallRange y)
    (m n : ℕ) (hm : 50 ≤ m) (hn : m ≤ n) :
    0 ≤ B y n ∧ (m:ℝ)^3*B y n ≤ B x n := by
  have nn : 50 ≤ n := le_trans hm hn
  have nt : 50 ≤ (n:ℝ) := by exact_mod_cast nn
  have gn := small_growth hy n
  have bp := gn.1
  refine ⟨bp,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 from pow_pos (by linarith) _)
  calc
    _ ≤ (n:ℝ)^2*(n^3*(7/2:ℝ)^n) := by gcongr; exact gn.2
    _ = (n:ℝ)^5 * (7/2:ℝ)^n := by ring
    _ ≤ _ := le_trans (suppress3 n nn) (shift_growth hx n (by omega))

theorem transfer3 {t P Q U V : ℝ} (ht : 50 ≤ t)
    (hp : 0 < P) (h : ErrorBand 80 t P Q) (hc : Q ≤ 2*P)
    (hu : (t^3-2)*P ≤ t^3*U) (hv : (t^3-2)*Q ≤ t^3*V)
    (hu' : U ≤ P) (hv' : V ≤ Q) : 0 < U ∧ ErrorBand 100 t U V := by
  have tp : 0 < t := by linarith
  have t2 : 100 ≤ t^3 := by nlinarith [show (50:ℝ)^3 ≤ t^3 by gcongr]
  have t3 : 3/2*t ≤ t^3 := by
    nlinarith [mul_le_mul_of_nonneg_left (show (50:ℝ)^2 ≤ t^2 by gcongr) tp.le]
  have hm : 84*P ≤ 100*U := by nlinarith
  have hu2 : 3/2*t*(P-U) ≤ 2*P := by
    nlinarith [mul_le_mul_of_nonneg_right t3 (sub_nonneg.mpr hu')]
  refine ⟨by linarith,?_⟩
  obtain ⟨l,r⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor
  · linear_combination hm + l + hv + 2*hc + (t^3+3/2*t)*hu'
  · linear_combination hm + r + hu + hu2 + t^3*hv'

theorem difference_band {x y : ℝ} (hx : ShiftRange x) (hy : SmallRange y)
    (n : ℕ) (hn : 50 ≤ n) :
    0 < D x y (n+1)^2 ∧ ErrorBand 100 n (D x y (n+1)^2) (D x y n*D x y (n+2)) := by
  have ht : 50 ≤ (n:ℝ) := by exact_mod_cast hn
  have m : 1 < (n:ℝ)^3 := by nlinarith [show (50:ℝ)^3 ≤ n^3 by gcongr]
  have a0 := (barriers hx n (by omega)).pos
  have a1 := (barriers hx (n+1) (by omega)).pos
  have a2 := (barriers hx (n+2) (by omega)).pos
  have b0 := remainder3 hx hy n n hn le_rfl
  have b1 := remainder3 hx hy n (n+1) hn (by omega)
  have b2 := remainder3 hx hy n (n+2) hn (by omega)
  have u := pair_window a1.le b1.1 a1.le b1.1 m b1.2 b1.2
  have v := pair_window a0.le b0.1 a2.le b2.1 m b0.2 b2.2
  unfold D
  exact transfer3 ht (sq_pos_of_pos a1) (sharp_shift hx _ (by omega))
    (twice hx _ (by omega)) (by simpa only [pow_two] using u.1) v.1
    (by simpa only [pow_two] using u.2) v.2

def defect (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n:ℝ)^2 * (b n * b (n+2) / b (n+1)^2 - 1)

theorem uniform_estimate {x y : ℝ} (hx : ShiftRange x) (hy : SmallRange y)
    (n : ℕ) (hn : 50 ≤ n) : |defect (D x y) n - 3/2| ≤ 100/(n:ℝ) := by
  obtain ⟨p,h⟩ := difference_band hx hy n hn
  have nt : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (le_div_iff₀ nt).mpr
  apply le_of_mul_le_mul_right _ p
  rw [← abs_of_pos nt,← abs_mul]
  rw [← abs_of_pos p,← abs_mul,abs_of_pos p]
  unfold ErrorBand at h
  refine le_trans (le_of_eq ?_) h
  apply congrArg abs
  unfold defect
  have nn : D x y (n+1) ≠ 0 := by intro k; rw [k] at p; norm_num at p
  field_simp [nn]

theorem uniform_limit (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x y : ℝ, ShiftRange x → SmallRange y →
      |defect (D x y) n - 3/2| < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (100/ε)
  refine ⟨max 50 k, fun n hn x y hx hy => ?_⟩
  obtain ⟨h,j⟩ := max_le_iff.mp hn
  have nt : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply lt_of_le_of_lt (uniform_estimate hx hy n h)
  rw [div_lt_iff₀ nt,mul_comm]
  exact (div_lt_iff₀ he).mp (lt_of_lt_of_le hk (by exact_mod_cast j))

theorem effective (n : ℕ) (hn : 50 ≤ n) :
    |defect (fun i => (a i:ℝ)) n - 3/2| ≤ 100/(n:ℝ) := by
  have e : defect (D φ ψ) n = defect (fun i => (a i:ℝ)) n := by
    simp only [defect,D,← a_eq]
    have c : 0 < φ-ψ := by linarith [Real.goldenRatio_pos,Real.goldenConj_neg]
    rw [mul_pow,mul_mul_mul_comm, ← sq (φ-ψ), mul_div_mul_right _ _ (pow_ne_zero _ c.ne')]
  rw [← e]
  exact uniform_estimate roots.1 roots.2 n hn

end
end CF
