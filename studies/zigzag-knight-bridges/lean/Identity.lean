import Centered

open Finset
namespace Zigzag
noncomputable section

theorem residual_value {n : ℕ} (hn : 5 ≤ n) (m : ℕ) {f h d : Fn}
    (x : ℝ) (hx1 : L x * h x (t n) (r n) = f x (t n) (r n))
    (hx2 : h (x+4*t n) (t n) (r n) =
       h x (t n) (r n) + 4*t n * d x (t n) (r n)) :
    centered n (m+1) f x (t n) (r n) = residual n m h d x (t n) (r n) +
      dn x (t n) (r n) * (Real.sqrt n / 2 * centered n m h x (t n) (r n)) -
      up x (t n) (r n) * (Real.sqrt n / 2 * centered n m h (x+4*t n) (t n) (r n)) := by
  have H :
      ∑ j ∈ range m, factor n m j * centered n j (tilted h) x (t n) (r n) =
      (∑ j ∈ range m, factor n m j * Z n x^j) *
       (up x (t n) (r n) * h (x+4*t n) (t n) (r n)) := by
    simp only [centered,tilted,sum_mul,mul_assoc]
  have H' : dn x (t n) (r n) = (x-q)*L x+t n*G x (t n) (r n)+up x (t n) (r n) :=
    sub_eq_iff_eq_add.mp (kernel _ _ _)
  have H'' : Real.sqrt n / 2 * (Z n (x+4*t n))^m =
      Real.sqrt n / 2 * Z n x ^ m +
      ∑ j ∈ range m, factor n m j * Z n x^j := by
    rw [Z_shift hn,bin_shift,mul_add,← mul_assoc,sigma_mul hn,one_mul]
  rw [residual,H]
  unfold centered
  rw [T,H',← hx1,← mul_assoc (Real.sqrt n / 2) (Z n (x+4*t n)^m),H'',hx2]
  rw [pow_succ,← scale hn]
  have hz : Z n x = Real.sqrt n/2*(x-q) := rfl
  rw [hz]
  ring

theorem moment_identity {n : ℕ} (hn : 5 ≤ n) (m : ℕ) {f h d : Fn}
    (H : ∀ x y z, 0 ≤ x → L x * h x y z = f x y z)
    (D : ∀ x y z, 0 ≤ x → 0 ≤ y → h (x+4*y) y z = h x y z + 4*y*d x y z) :
    M n (m+1) f = sigma n / 2 * M n m (T (fun _ _ _ => 0) h d) +
      ∑ j ∈ range m, factor n m j * M n j (tilted h) := by
  have hc : t n * n = 1 := (scaled hn 0).2.1
  rw [← residual_avg]
  have hs : E n (centered n (m+1) f) =
      0 + t n * E n (fun x y z => n * residual n m h d x y z) := by
    refine stein (h := fun x y z => Real.sqrt n / 2 * centered n m h x y z) hn ?_
    intro x hx
    rw [zero_add,← mul_assoc,hc,one_mul]
    exact residual_value hn m x (H _ _ _ hx) (D _ _ _ hx (t_pos hn).le)
  rw [M,hs,avg_mul,zero_add,← mul_assoc,hc,one_mul]

theorem tilted_at {h : Fn} (z : ℝ) :
    tilted h q 0 z = q^4 * h q 0 z := by
  have hu : up q 0 z = q^4 := by
    have H := kernel q 0 z
    simp [dn] at H
    linarith
  simp only [tilted,hu,mul_zero,add_zero]

end
end Zigzag
