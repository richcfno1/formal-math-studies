import Envelope
import Terminal

/-! Quantitative comparison with a design for a single terminal time. -/
noncomputable section
open Finset
namespace Last
variable {h b : ℕ → ℝ} {N n t i : ℕ} {R C r a u : ℝ}

def q (n : ℕ) := √((finalPrep n).2)

theorem q_identity (n : ℕ) : q n = √(work (finalGrid (n+1)) (n+1)) := by
  have hw := final_tail n (Nat.lt_succ_self n)
  simpa [q,tail,work] using congrArg Real.sqrt hw.symm

theorem q_floor (n : ℕ) : 1 ≤ q n := by
  rw [q_identity]
  exact Real.le_sqrt_of_sq_le (by simpa using final_total (N:=n+1) (by omega))

theorem q_step (n : ℕ) : q (n+1)^2 = q n^2+2*q n := by
  have hw : 0 ≤ (finalPrep n).2 := by
    exact (Real.sqrt_pos.mp (zero_lt_one.trans_le (q_floor n))).le
  unfold q
  rw [finalPrep]
  dsimp only
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt hw]

theorem q_bounds (n : ℕ) : (n:ℝ)/2+1 ≤ q n ∧ q n ≤ n+1 := by
  induction n with
  | zero => simp [q,finalPrep]
  | succ n ih =>
    have h₁ : q n + 1/2 ≤ q (n+1) := by
      nlinarith [q_step n,q_floor n,q_floor (n+1)]
    have h₂ : q (n+1) ≤ q n+1 := by
      nlinarith [q_step n,q_floor n,q_floor (n+1)]
    push_cast
    constructor <;> linarith

theorem log_step {x y : ℝ} (hx : 1 ≤ x) (he : y^2=x^2+2*x) (hy : 1 ≤ y) :
    |2*(1+x-y)-(Real.log y-Real.log x)| ≤ 1/x-1/y := by
  have hx' := zero_lt_one.trans_le hx
  have hy' := zero_lt_one.trans_le hy
  have h₁ : x ≤ y := by nlinarith
  have h₂ : y ≤ x+1 := by nlinarith
  have h₃ : 2*(1+x-y) ≤ y/x-1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hx']
    nlinarith [sq_nonneg (x-y)]
  have h₄ : 1-x/y ≤ 2*(1+x-y) := by
    rw [sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ hy']
    nlinarith [sq_nonneg (x-y)]
  have h₅ : (y/x-1)-(1-x/y) ≤ 1/x-1/y := by
    field_simp
    linarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  exact abs_le.mpr ⟨by linarith [log_increment hy' hx'],by linarith [log_increment hx' hy']⟩

theorem q_log (n : ℕ) :
    |2*((n:ℝ)+1-q n)-Real.log (q n)| ≤ 1-1/q n := by
  induction n with
  | zero => simp [q,finalPrep]
  | succ n ih =>
    have hd := log_step (q_floor n) (q_step n) (q_floor (n+1))
    push_cast
    obtain ⟨hl,hr⟩ := abs_le.mp hd
    obtain ⟨hl',hr'⟩ := abs_le.mp ih
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem terminal_scale (n : ℕ) :
    |2*((n:ℝ)+1-q n)-Real.log ((n:ℝ)+1)| ≤ 1+Real.log 2 := by
  have hp := zero_lt_one.trans_le (q_floor n)
  have hq := q_bounds n
  have h₁ := Real.log_le_log hp hq.2
  have h₂ := Real.log_le_log (by positivity : 0 < (n:ℝ)+1)
    (by linarith : (n:ℝ)+1 ≤ 2*q n)
  rw [Real.log_mul (by norm_num) hp.ne'] at h₂
  have h₃ := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  obtain ⟨hl,hr⟩ := abs_le.mp (q_log n)
  have hw := one_div_pos.mpr hp
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem two_steps :
    work (grid 2) 2 = 3/2 ∧ work (finalGrid 2) 2 = 3 ∧
    best 2 1 = 1/√3 ∧ finalBest 2 1 = 1/(2*√3) := by
  have e : √(4:ℝ) = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have h₁ : work (grid 2) 2 = 3/2 := by
    norm_num [work_succ,work,Finset.sum_range_succ,grid,prep,e]
  have h₂ : work (finalGrid 2) 2 = 3 := by
    norm_num [work_succ,work,Finset.sum_range_succ,finalGrid,finalPrep]
  refine ⟨h₁,h₂,?_,by rw [finalBest,h₂]⟩
  rw [best,h₁,show (2:ℝ)*√(3/2/((2:ℕ):ℝ))=√3 by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr (by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      norm_num) |>.symm]

end Last
