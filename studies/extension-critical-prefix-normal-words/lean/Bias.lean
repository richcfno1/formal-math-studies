import Moment

namespace PN
open Finset Real
noncomputable section
open scoped Classical

variable {n : ℕ}

def bias (D : ℝ) (i : Fin n) : ℝ := min 1 (D / √((i.val:ℝ)+1))

theorem tame {D : ℝ} (hd : 0 ≤ D) (i : Fin n) : |bias D i| ≤ 1 := by
  unfold bias
  rw [abs_of_nonneg (by positivity)]
  exact min_le_left _ _

theorem harmonic_est (n : ℕ) :
    (∑ i ∈ range n, 1 / ((i:ℝ)+1)) ≤ 1 + log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    by_cases hz : n = 0
    · simp [hz]
    have np : 0 < (n:ℝ) := by positivity
    have b := log_le_sub_one_of_pos (show 0 < (n:ℝ)/((n:ℝ)+1) by positivity)
    rw [log_div (by positivity) (by positivity)] at b
    have a : 1/((n:ℝ)+1) + (n:ℝ)/((n:ℝ)+1) = 1 := by field_simp; ring
    linarith

theorem bias_square {D : ℝ} (hD : 0 ≤ D) (n : ℕ) :
    (∑ i : Fin n, bias D i ^ 2) ≤ D^2 * (1+log n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_est n) (sq_nonneg D))
  rw [← Fin.sum_univ_eq_sum_range,mul_sum]
  apply sum_le_sum
  intro i _
  unfold bias
  refine le_trans (pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2) ?_
  rw [div_pow,sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

theorem heavy {D : ℝ} (hd : 0 ≤ D) {k : ℕ} (hb : (k:ℝ) ≤ D^2)
    {i : Fin n} (hi : i ∈ seg n 0 k) : bias D i = 1 := by
  rw [mem_seg] at hi
  have h : (i.val:ℝ)+1 ≤ k := by exact_mod_cast (show i.val+1 ≤ k by omega)
  have e := sqrt_le_iff.mpr ⟨hd,h.trans hb⟩
  exact min_eq_left ((one_le_div (by positivity)).mpr e)

theorem front {D : ℝ} (hd : 0 ≤ D) {k : ℕ} (hk : D^2 < (k:ℝ)) (hn : k ≤ n) :
    (k:ℝ) * (D/√k) ≤ ∑ i ∈ seg n 0 k, bias D i := by
  have kp : 0 < (k:ℝ) := lt_of_le_of_lt (sq_nonneg _) hk
  have z : D / √k ≤ 1 := (div_le_one (by positivity)).mpr (le_sqrt_of_sq_le hk.le)
  calc
    _ = ∑ _i ∈ seg n 0 k, D / √k := by simp [seg_card (s := 0) (k := k) (by omega : 0+k ≤ n)]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      rw [mem_seg] at hi
      apply le_min z
      apply div_le_div_of_nonneg_left hd (by positivity)
      apply sqrt_le_sqrt
      exact_mod_cast (show i.val+1 ≤ k by omega)

theorem rear {D : ℝ} (hd : 0 ≤ D) {s k : ℕ} (hs : k ≤ s) (hn : s+k ≤ n)
    (hk : 0 < (k:ℝ)) :
    (∑ i ∈ seg n s k, bias D i) ≤ (19/20) * (k:ℝ) * (D/√k) := by
  let a := D/√k
  let f (i : Fin n) := if i ∈ seg n (s+k/2) (k-k/2) then a/10 else 0
  have p (i : Fin n) (hi : i ∈ seg n s k) : bias D i + f i ≤ a := by
    rw [mem_seg] at hi
    unfold f
    split
    · rename_i he
      rw [mem_seg] at he
      have more : 3 * (k:ℝ) ≤ 2 * ((i.val:ℝ)+1) := by
        exact_mod_cast (show 3*k ≤ 2*(i.val+1) by omega)
      have sqrtbound : 10 * √(k:ℝ) ≤ 9*√((i.val:ℝ)+1) := by
        have sk := sq_sqrt hk.le
        have si := sq_sqrt (show 0 ≤ (i.val:ℝ)+1 by positivity)
        have p1 : 0 ≤ 9*√((i.val:ℝ)+1) := by positivity
        nlinarith [sq_nonneg (10*√(k:ℝ)-9*√((i.val:ℝ)+1))]
      have upper : D / √((i.val:ℝ)+1) ≤ 9*a/10 := by
        unfold a
        field_simp
        linarith [mul_le_mul_of_nonneg_left sqrtbound hd]
      unfold bias
      linarith [min_le_right (1:ℝ) (D/√((i.val:ℝ)+1))]
    rw [add_zero]
    apply le_trans (min_le_right _ _)
    exact div_le_div_of_nonneg_left hd (by positivity)
      (sqrt_le_sqrt (by exact_mod_cast (show k ≤ i.val+1 by omega)))
  have g := sum_le_sum p
  have h : (seg n s k).filter (fun i => i ∈ seg n (s+k/2) (k-k/2)) =
      seg n (s+k/2) (k-k/2) := by
    ext i
    simp only [mem_filter,mem_seg]
    omega
  unfold f at g
  rw [sum_add_distrib,← sum_filter,h,sum_const,sum_const,seg_card hn,
      seg_card (show s+k/2 + (k-k/2) ≤ n by omega),nsmul_eq_mul,nsmul_eq_mul] at g
  have half : (k:ℝ) ≤ 2 * ((k-k/2:ℕ):ℝ) := by exact_mod_cast (show k ≤ 2*(k-k/2) by omega)
  have nn : 0 ≤ a := by unfold a; positivity
  change _ ≤ _ * _ * a
  linarith [mul_le_mul_of_nonneg_right half nn]

end
end PN
