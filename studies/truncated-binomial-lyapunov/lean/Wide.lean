import Polynomial

namespace Bins
noncomputable section
open Finset Filter Topology
variable {n m i j k : ℕ} {x y t B : ℝ}

theorem half_mass (h : n≤2*m+1) : Z n n ≤ 2*Z n m := by
  have e := fold h (fun _ => 1) (fun _ => by norm_num) (by intros;rfl)
  simpa only [constant,mul_one] using e

theorem mass_le (b : m≤n) : Z n m ≤ Z n n :=
  sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ b)) (fun i _ _ => wn n i)

theorem wide_fourth (h : n≤2*m+1) (b : m≤n) : Q n m ≤ 6*(n:ℝ)^2 := by
  have r := shift n m (n/2)
  have e := longer b n (fun i => ((i:ℝ)-n/2)^4) (fun _ => by positivity)
  have s : 16*total n n (fun i => ((i:ℝ)-n/2)^4)=M n 4 := by
    rw [← scale,M]
    congr 1
    funext i
    unfold z
    ring
  rw [m4] at s
  apply le_of_mul_le_mul_right _ (zp n m)
  linarith [mul_le_mul_of_nonneg_left (half_mass h) (sq_nonneg (n:ℝ)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (zp n n).le]

theorem wide_variance (h : n≤2*m+1) (b : m≤n) (u : 2≤n) : (n:ℝ) ≤ 1024*V n m := by
  let t := 2*mean n m-n
  have r := full_distance u t
  have e := fold h (fun i => (|z n i|-|t|)^2) (fun i => sq_nonneg _) (by
    intro i hi
    have : z n (n-i)= -z n i := by unfold z;rw [Nat.cast_sub hi];ring
    rw [this,abs_neg])
  have s : total n m (fun i => (|z n i|-|t|)^2) ≤
      total n m (fun i => 4*((i:ℝ)-mean n m)^2) := by
    apply mono
    intro i _
    have q := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (z n i) t) 2
    rw [sq_abs,sq_abs] at q
    exact q.trans (by unfold z t;apply le_of_eq;ring)
  rw [scale,← tv] at s
  apply le_of_mul_le_mul_right _ (zp n m)
  linarith [mul_le_mul_of_nonneg_left (mass_le b) (Nat.cast_nonneg (α:=ℝ) n)]

end
end Bins
