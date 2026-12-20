import Second

namespace Sun
noncomputable section
open Finset

def ratio (x : ℝ) (n : ℕ) := R x (n+1) / R x n
def gap (x : ℝ) (n : ℕ) := R x n * R x (n+2)^3 - R x (n+1)^3 * R x (n+3)

theorem strict_concavity {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 4 ≤ n) :
    ratio x n + ratio x (n+2) < 2 * ratio x (n+1) := by
  have h : F x n + F x (n+2) < 2*F x (n+1) := by
    by_cases hm : n ≤ 11
    · exact Poly.conc_base hx n hn hm
    have e := (curvature hx n (by omega)).1
    by_contra! q
    have k : 0 ≤ F x n - 2*F x (n+1) + F x (n+2) := by linarith
    have u : 0 ≤ E (F x) n := mul_nonneg (by positivity) k
    linarith
  have hz := zpos hx
  have v (i : ℕ) : ratio x i = Z x * F x i := by
    unfold F ratio
    rw [mul_comm (Z x) (R x i), ← div_div, mul_div_cancel₀ _ hz.ne']
  rw [v n,v (n+2),v (n+1)]
  linear_combination Z x*h

theorem strict_log {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 4 ≤ n) :
    ratio x n * ratio x (n+2) < ratio x (n+1)^2 := by
  have r (i : ℕ) (hi : 1 ≤ i) : 0 < ratio x i :=
    div_pos (R_pos hx _ (by omega)) (R_pos hx i hi)
  have c := strict_concavity hx n hn
  have p := r n (by omega)
  have q := r (n+2) (by omega)
  nlinarith [sq_nonneg (ratio x n - ratio x (n+2)),
    pow_lt_pow_left₀ c (by positivity) (show 2 ≠ (0:ℕ) by decide)]

theorem gap_id {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 1 ≤ n) :
    gap x n = (ratio x (n+1)^2 - ratio x n * ratio x (n+2)) *
      (R x n * R x (n+1)^2 * R x (n+2)) := by
  have a := R_pos hx n hn
  have b := R_pos hx (n+1) (by omega)
  have c := R_pos hx (n+2) (by omega)
  unfold gap ratio
  field_simp

def raw (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), (n.choose k : ℝ) * ((n+k).choose k : ℝ) / (2*k-1)
theorem raw_eq (n : ℕ) : raw n = R 1 n := by simp [R,raw]

/-- Sun, J. Inequal. Appl. 2018:24, Conjecture 4.7. First triple starts at 4. -/
theorem journal :
    (∀ n : ℕ, 1 ≤ n → 0 < raw n) ∧
    (∀ n : ℕ, 4 ≤ n → (raw (n+1)/raw n) * (raw (n+3)/raw (n+2)) <
      (raw (n+2)/raw (n+1))^2) := by
  simp only [raw_eq]
  exact ⟨fun n h => R_pos le_rfl n h,fun n h => strict_log le_rfl n h⟩

theorem sharp :
    (raw 5/raw 4)^2 < (raw 4/raw 3) * (raw 6/raw 5) := by
  norm_num [raw,sum_range_succ,Nat.choose]

end
end Sun
