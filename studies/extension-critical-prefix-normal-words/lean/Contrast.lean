import Bias

namespace PN
open Finset Real
noncomputable section
open scoped Classical

variable {n : ℕ}

def contrast (I J : Finset (Fin n)) (a : ℝ) (i : Fin n) :=
  (if i ∈ J then a else 0) - (if i ∈ I then a else 0)

theorem contrast_bound {I J : Finset (Fin n)} {a : ℝ} (h : |a| ≤ 1) (i : Fin n) :
    |contrast I J a i| ≤ 1 := by
  unfold contrast
  split_ifs <;> simp [h]

theorem contrast_sum (I J : Finset (Fin n)) (m : Fin n → ℝ) (a : ℝ) :
    (∑ i, m i * contrast I J a i) = ((∑ i ∈ J, m i) - ∑ i ∈ I, m i) * a := by
  simp [contrast,mul_sub,mul_ite,sum_sub_distrib,sub_mul,sum_mul]

theorem contrast_square {I J : Finset (Fin n)} (d : Disjoint I J) (a : ℝ) :
    (∑ i, contrast I J a i ^ 2) = ((I.card:ℝ) + J.card) * a^2 := by
  have e (i : Fin n) : contrast I J a i ^ 2 =
      (if i ∈ I then a^2 else 0) + (if i ∈ J then a^2 else 0) := by
    unfold contrast
    by_cases h : i ∈ I
    · simp [h,disjoint_left.mp d h]
    by_cases g : i ∈ J <;> simp [g,h]
  simp [e,sum_add_distrib,add_mul]

theorem contrast_sign (I J : Finset (Fin n)) (a : ℝ) (w : Word n) :
    Z (contrast I J a) w = (S J w - S I w) * a := by
  unfold Z S
  rw [← contrast_sum I J (fun i => sign (w i))]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem signed_ones (w : Word n) {s k : ℕ} (h : s+k ≤ n) :
    S (seg n s k) w = 2*(ones w s k:ℝ)-k := by
  have e (b : Bool) : sign b = 2*(digit b:ℝ)-1 := by cases b <;> norm_num [sign,digit]
  simp [ones,S,e,sum_sub_distrib,seg_card h,mul_sum]

theorem weighted_bound {s k : ℕ} (hs : k ≤ s) (hn : s+k ≤ n)
    {T : ℝ} (ht : 0 ≤ T) (large : (100*T)^2 < (k:ℝ)) :
    avg (fun w => W (n := n) (bias (100*T)) w *
        exp (Z (contrast (seg n 0 k) (seg n s k) (T/√k)) w)) ≤ exp (-3*T^2) := by
  have dis : Disjoint (seg n 0 k) (seg n s k) := by
    simp only [disjoint_left,mem_seg]
    intros
    omega
  have hd : 0 ≤ 100*T := by positivity
  have hk : 0 < (k:ℝ) := lt_of_le_of_lt (sq_nonneg _) large
  have h : |T/√k| ≤ 1 := by
    rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
    apply le_sqrt_of_sq_le
    nlinarith
  refine le_trans (moment (tame hd) (contrast_bound h)) (exp_le_exp.mpr ?_)
  rw [sum_add_distrib,contrast_sum,contrast_square dis,seg_card hn,
    seg_card (show 0+k ≤ n by omega)]
  have u := front hd large (show k ≤ n by omega)
  have v := rear hd hs hn hk
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (sub_le_sub v u) (show 0 ≤ T/√k by positivity)) _) ?_
  rw [div_pow,sq_sqrt hk.le]
  have sk : 0 < √(k:ℝ) := by positivity
  field_simp
  nlinarith [sq_sqrt hk.le]

end
end PN
