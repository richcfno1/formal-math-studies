import Source
import Variance

open Real MeasureTheory
noncomputable section
namespace Zhao

def normalized (n k : ℕ) (v : ℝ) :=
  v * (X v/3)^n * ((X v - 1)/2)^k
def degree (n k : ℕ) := 4*(n+k)+1
def ready (n k : ℕ) := 96 * (degree n k + 2)^3 < 2^n

theorem scale (n k : ℕ) (v : ℝ) :
    (3^n*2^k) * normalized n k v = weight n k v := by
  rw [normalized,weight,div_pow,div_pow]
  field_simp

theorem upper_end {v : ℝ} (hv : 5/8 ≤ v) (hv' : v ≤ 1) :
    v^4 ≤ (X v-1)/2 ∧ v^4 ≤ X v/3 := by
  have hp : 0 ≤ v := by linarith
  have he : 1 ≤ v+v^2+v^3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hv 2]
  have h : v^4 ≤ (X v-1)/2 := by
    unfold X
    linarith [mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr he)]
  exact ⟨h,h.trans (by unfold X;linarith)⟩

theorem positive_side (n k : ℕ) {v : ℝ} (hv : 5/8 ≤ v) (hv' : v ≤ 1) :
    v^(degree n k) ≤ normalized n k v := by
  obtain ⟨h₁,h₂⟩ := upper_end hv hv'
  have hp : 0 ≤ v := by linarith
  have hh := (show 0 ≤ v^4 by positivity).trans h₂
  rw [degree,pow_succ',pow_mul,pow_add,normalized,← mul_assoc]
  gcongr

theorem small_side (n k : ℕ) {v : ℝ} (hl : 0 ≤ v) (hv : v ≤ 5/8) :
    |normalized n k v| ≤ (1/2)^n ∧ v^(degree n k) ≤ (1/2)^n := by
  have h₁ : |X v/3| ≤ 1/2 := by unfold X; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h₂ : |(X v-1)/2| ≤ 1 := by unfold X; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hv' : v ≤ 1 := by linarith
  constructor
  · rw [normalized,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg hl]
    calc
      _ ≤ 1 * (1/2:ℝ)^n * 1 :=
        mul_le_mul (mul_le_mul hv' (pow_le_pow_left₀ (abs_nonneg _) h₁ n)
          (by positivity) (by norm_num)) (pow_le_one₀ (abs_nonneg _) h₂)
            (by positivity) (by positivity)
      _ = _ := by ring
  · have hh : v^4 ≤ 1/2 := (pow_le_pow_left₀ hl hv 4).trans (by norm_num)
    calc
      _ ≤ v^(4*n) := pow_le_pow_of_le_one hl hv' (by unfold degree;omega)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hh _

theorem dominates (n k : ℕ) {v : ℝ} (hl : 0 ≤ v) (hv : v ≤ 1) :
    v^(degree n k) ≤ normalized n k v + 2*(1/2)^n := by
  rcases le_total (5/8) v with he|he
  · exact (positive_side n k he hv).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨ha,hb⟩ := small_side n k hl he
  linarith [(abs_le.mp ha).1]

theorem integrated (n k : ℕ) (a b : ℝ) :
    mean (fun v => v^(degree n k) * test a b v) ≤
    mean (fun v => normalized n k v * test a b v) + 4*(1/2)^n*(a^2+b^2) := by
  rw [← mean_const (4*(1/2)^n*(a^2+b^2)), ← mean_add]
  · apply mean_mono
    · unfold test;fun_prop
    · unfold normalized test X; fun_prop
    intro v hl hh
    calc
      _ ≤ (normalized n k v + 2*(1/2)^n) * test a b v :=
        mul_le_mul_of_nonneg_right (dominates n k hl hh) (sq_nonneg _)
      _ ≤ _ := by
        linarith [mul_le_mul_of_nonneg_left (test_bound a b hl hh)
          (by positivity : (0:ℝ) ≤ (1/2)^n)]
  all_goals first | exact continuous_const | unfold normalized test X;fun_prop

end Zhao
