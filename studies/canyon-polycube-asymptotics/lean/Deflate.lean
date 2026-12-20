import Roots

open Finset
namespace Canyon

noncomputable def C (l n : ℕ) : ℝ := 4*ways l n
noncomputable def e1 (n : ℕ) := C 1 n - gold*phi^n
noncomputable def e2 (n : ℕ) := C 2 n - alpha*beta^n

theorem rec1 (n : ℕ) : C 1 (n+2) = C 1 (n+1) + C 1 n := by
  simp [C,first,mul_add]
theorem rec2 (n : ℕ) :
    C 2 (n+4) + C 2 (n+1) = C 2 (n+3)+C 2 (n+2)+C 2 n := by
  have h : ((ways 2 (n+4)):ℝ) + ways 2 (n+1) =
      ways 2 (n+3) + (ways 2 (n+2):ℝ) + ways 2 n := by exact_mod_cast second n
  unfold C
  linarith

theorem shrink (n : ℕ) : e1 (n+1) + (phi-1)*e1 n = 0 := by
  have a := golden.1
  induction n with
  | zero =>
    simp only [e1,C,initials.1,ways_zero,Nat.cast_zero,Nat.cast_one,Nat.zero_add,pow_one,pow_zero]
    linarith [golden.2.2.2.2.2]
  | succ n ih =>
    unfold e1 at *
    rw [rec1]
    linear_combination phi*ih - C 1 n * a

theorem bound1 (n : ℕ) : |e1 n| ≤ 4 := by
  induction n with
  | zero =>
    simp only [e1,C,ways_zero,Nat.cast_one,pow_zero,abs_le]
    constructor <;> linarith [golden.2.2.2.1,golden.2.2.2.2.1]
  | succ n ih =>
    rw [show e1 (n+1) = -((phi-1)*e1 n) by linarith [shrink n],abs_neg,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [golden.2.1],by linarith [golden.2.2.1]⟩)).trans ih

theorem deflate (n : ℕ) :
    C 2 (n+3)+s*C 2 (n+2)+t*C 2 (n+1)+r*C 2 n = 4*(s+r)*beta^n := by
  obtain ⟨a,b,c⟩ := coeffs
  have f : beta = 1+s := by unfold s; ring
  induction n with
  | zero => simp [C,initials,ways_zero]; ring
  | succ n ih =>
    rw [pow_succ]
    change C 2 (n+4) + s*C 2 (n+3) + t*C 2 (n+2) + r*C 2 (n+1) = _
    linear_combination beta*ih + rec2 n - C 2 (n+3)*f -
      C 2 (n+2)*a - C 2 (n+1)*b - C 2 n*c

theorem reduced (n : ℕ) :
    e2 (n+3) = -(s*e2 (n+2) + t*e2 (n+1)+r*e2 n) := by
  have h : alpha*den = 4*(s+r) := by
    unfold alpha
    exact div_mul_cancel₀ _ decimal_bounds.1.ne'
  unfold den at h
  unfold e2
  linear_combination deflate n - beta^n*h

theorem contract (n : ℕ)
    (p : |e2 n| ≤ 5*(1.5:ℝ)^n)
    (u : |e2 (n+1)| ≤ 5*(1.5:ℝ)^(n+1))
    (v : |e2 (n+2)| ≤ 5*(1.5:ℝ)^(n+2)) :
    |e2 (n+3)| ≤ 5*(1.5:ℝ)^(n+3) := by
  rw [reduced,abs_neg]
  obtain ⟨a,b,c,d,f,g⟩ := coarse
  have s1 : |s| ≤ 0.52 := by rw [abs_of_pos a]; exact b.le
  have t1 : |t| ≤ 0.25 := by rw [abs_of_neg d]; linarith
  have r1 : |r| ≤ 0.67 := by rw [abs_of_pos f]; exact g.le
  calc
    _ ≤ |s*e2 (n+2)| + |t*e2 (n+1)| + |r*e2 n| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ 0.52*(5*1.5^(n+2)) + 0.25*(5*1.5^(n+1)) + 0.67*(5*1.5^n) := by
      simp only [abs_mul]
      gcongr
    _ ≤ _ := by
      simp only [pow_add]
      linarith [show (0:ℝ) ≤ 1.5^n by positivity]

theorem bound2 (n : ℕ) : |e2 n| ≤ 5*(1.5:ℝ)^n := by
  have a := decimal_bounds.2
  have p : 0 < alpha := by linarith
  have g := beta_bounds
  have u : alpha*beta ≤ 1*1.52 := by
    have hb : 0 < beta := by linarith
    gcongr <;> linarith
  have w : alpha*beta^2 ≤ 1*1.52^2 := by
    have hb : 0 < beta := by linarith
    gcongr <;> linarith
  match n with
  | 0 => simp only [e2,C,ways_zero,Nat.cast_one,pow_zero,abs_le]; constructor <;> linarith
  | 1 =>
    have hb : 0 < beta := by linarith
    simp only [e2,C,initials.2.1,Nat.cast_zero,pow_one,abs_le]
    constructor <;> linarith [mul_pos p hb]
  | 2 =>
    simp only [e2,C,initials.2.2.1,Nat.cast_one,abs_le]
    constructor <;> linarith [mul_nonneg p.le (sq_nonneg beta)]
  | j+3 => exact contract j (bound2 j) (bound2 (j+1)) (bound2 (j+2))

end Canyon
