import Center

namespace Bins
noncomputable section
open Finset Filter Topology
variable {n m i j k : ℕ} {x y t B : ℝ}

def Narrow (B : ℝ) (n m : ℕ) : Prop :=
  1≤B ∧ m≤n ∧ B*m ≤ (B-1)*(n-(m:ℝ))

theorem adjacent (h : i<n) :
    w n (i+1)*((i:ℝ)+1) = w n i*((n:ℝ)-i) := by
  have t := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n i)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_sub h.le] at t
  exact t

theorem ratio (h : Narrow B n m) (q : i<m) :
    B*w n i ≤ (B-1)*w n (i+1) := by
  obtain ⟨a,b,c⟩ := h
  have v : (i:ℝ)+1≤(m:ℝ) := by exact_mod_cast q
  have d : B*((i:ℝ)+1) ≤ (B-1)*(n-(i:ℝ)) := by
    nlinarith
  have f : 0<(n:ℝ)-i := by exact sub_pos.mpr (by exact_mod_cast (q.trans_le b))
  apply le_of_mul_le_mul_right _ f
  rw [mul_assoc,← adjacent (q.trans_le b)]
  linarith [mul_le_mul_of_nonneg_right d (wn n (i+1))]

theorem narrow_mass (h : Narrow B n m) : Z n m ≤ B*w n m := by
  have t : B*(∑ i ∈ range m, w n i) ≤ (B-1)*(∑ i ∈ range m,w n (i+1)) := by
    rw [mul_sum,mul_sum]
    exact sum_le_sum (fun i u => ratio h (mem_range.mp u))
  have u : (∑ i ∈ range m,w n (i+1))+w n 0 = Z n m := (sum_range_succ' (w n) m).symm
  have v : (∑ i ∈ range m,w n i)+w n m = Z n m := (sum_range_succ (w n) m).symm
  rw [eq_sub_of_add_eq u,eq_sub_of_add_eq v] at t
  linarith [mul_nonneg (sub_nonneg.mpr h.1) (wn n 0)]

theorem shift_weight (h : Narrow B n m) :
    B*total n m (fun i => ((m:ℝ)-i)^4) ≤ (B-1)*total n m (fun i => ((m:ℝ)-i+1)^4) := by
  let f (i : ℕ) := w n i*((m:ℝ)-i+1)^4
  have r : B*total n m (fun i => ((m:ℝ)-i)^4) ≤ (B-1)*(∑ i ∈ range m,f (i+1)) := by
    rw [total,sum_range_succ,sub_self,zero_pow (by decide : (4:ℕ)≠0),mul_zero,add_zero,mul_sum,mul_sum]
    apply sum_le_sum
    intro i hi
    unfold f
    rw [Nat.cast_add,Nat.cast_one,show (m:ℝ)-(i+1)+1=m-(i:ℝ) by ring,←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (ratio h (mem_range.mp hi)) (by positivity)
  refine r.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h.1))
  change _ ≤ ∑ i ∈ range (m+1), f i
  rw [sum_range_succ']
  exact le_add_of_nonneg_right (mul_nonneg (wn n 0) (by positivity))

end
end Bins
