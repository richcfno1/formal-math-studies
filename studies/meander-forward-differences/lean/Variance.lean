import Average

open Real MeasureTheory
noncomputable section
namespace Zhao

def test (a b v : ℝ) := (a + b*v)^2
def var (x : ℝ) := ratio x * (ratio (x+1) - ratio x)

theorem ratio_range {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ratio x ∧ ratio x ≤ 1 := by
  rw [ratio]
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem var_value {x : ℝ} (hx : 0 ≤ x) :
    var x = (2*x+1)/(4*(x+1)^2*(x+2)) := by
  unfold var ratio
  field_simp
  ring

theorem var_bound {x : ℝ} (hx : 0 ≤ x) : 1 ≤ 4*(x+2)^2*var x := by
  rw [var_value hx]
  field_simp
  nlinarith

theorem test_bound (a b : ℝ) {v : ℝ} (hl : 0 ≤ v) (hh : v ≤ 1) :
    test a b v ≤ 2*(a^2+b^2) := by
  have hh' : v^2 ≤ 1 := pow_le_one₀ hl hh
  unfold test
  nlinarith [sq_nonneg (a-b*v),mul_le_mul_of_nonneg_left hh' (sq_nonneg b)]

theorem test_lower (a b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    a^2+b^2 ≤ 12*(x+2)^2*(test a b (ratio x) + b^2 * var x) := by
  obtain ⟨hl,hh⟩ := ratio_range hx
  have hh' : ratio x ^2 ≤ 1 := pow_le_one₀ hl hh
  have h₁ : a^2+b^2 ≤ 2*test a b (ratio x) + 3*b^2 := by
    unfold test
    nlinarith [sq_nonneg (a+2*b*ratio x),mul_le_mul_of_nonneg_left hh' (sq_nonneg b)]
  apply h₁.trans
  rw [mul_add]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  · linarith [mul_le_mul_of_nonneg_left (var_bound hx) (sq_nonneg b)]

theorem test_moment (a b : ℝ) (m : ℕ) :
    mean (fun v => v^m * test a b v) =
      moment m * (test a b (ratio m) + b^2 * var m) := by
  have he : (fun v : ℝ => v^m * test a b v) =
      fun v => a^2 * v^m + (2*a*b * v^(m+1) + b^2 * v^(m+2)) := by
    ext; unfold test; ring
  rw [he,mean_add,mean_add,mean_mul,mean_mul,mean_mul]
  · change a^2 * moment m + (2*a*b * moment (m+1) + b^2 * moment (m+2)) = _
    rw [moment_next (m+1),moment_next m,Nat.cast_succ,var,test]
    ring
  all_goals fun_prop

theorem coercive (a b : ℝ) (m : ℕ) :
    a^2+b^2 ≤ 24*((m:ℝ)+2)^3 * mean (fun v => v^m * test a b v) := by
  rw [test_moment]
  refine (test_lower a b (Nat.cast_nonneg m)).trans ?_
  have hp : 0 ≤ test a b (ratio m) + b^2 * var m := by
    rw [var_value (Nat.cast_nonneg m),test]
    positivity
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp
  have h : 1 ≤ 2*((m:ℝ)+2)*moment m := by
    nlinarith [moment_bound m,moment_pos m]
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg ((m:ℝ)+2))]

end Zhao
