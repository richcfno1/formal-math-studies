import Counting
noncomputable section
namespace Lah
open Polynomial Finset Filter
variable {n i j : ℕ} {u v w : ℕ → ℝ} {p q : ℝ[X]} {a b x y : ℝ}

variable {l r k : ℕ}

def lahPolynomial (l r n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n+1), C (number l r n k : ℝ) * X^k

def lahParam (r m _i : ℕ) : ℝ := 2*(r:ℝ) + m

def normalized (l r m : ℕ) := row (lahParam r) (fun _ => 1) l m

theorem lah_parameters (hl : 0 < l) (hr : 0 < r) :
    Parameters (lahParam r) (fun _ => 1) l := by
  refine ⟨hl,fun _ => one_pos,fun m i _ => ?_,fun m i _ => ?_⟩
  · unfold lahParam
    positivity
  unfold lahParam
  push_cast
  linarith

theorem normalized_degree (hl : 0 < l) (hr : 0 < r) (m : ℕ) :
    (normalized l r m).natDegree = m := by
  obtain ⟨u,v,h,_⟩ := (lah_parameters hl hr).invariant m
  exact h.degree

theorem normalized_coeff (l r m k : ℕ) :
    (normalized l r (m+1)).coeff k =
      (if k=0 then 0 else (normalized l r m).coeff (k-1)) +
      (2*(r:ℝ)+m+k)^l * (normalized l r m).coeff k := by
  unfold normalized
  rw [row_coeff]
  simp [lahParam]

theorem shifted_coeff (hr : 0 < r) (l m k : ℕ) :
    (X^r * normalized l r (m+1)).coeff (k+1) =
      (X^r * normalized l r m).coeff k +
      ((r:ℝ) + m + (k+1:ℕ))^l * (X^r * normalized l r m).coeff (k+1) := by
  simp only [coeff_X_pow_mul']
  by_cases hk : r ≤ k
  · rw [ite_eq_left (show r ≤ k+1 by omega),ite_eq_left hk,
      ite_eq_left (show r ≤ k+1 by omega),normalized_coeff,
      ite_eq_right (show k+1-r ≠ 0 by omega),show k+1-r-1=k-r by omega]
    rw [Nat.cast_sub (show r ≤ k+1 by omega)]
    ring
  rw [ite_eq_right hk]
  by_cases he : r = k+1
  · subst r
    simp [normalized_coeff]
    ring_nf
    simp
  simp [show ¬ r ≤ k+1 by omega]

theorem coefficient (hl : 0 < l) (hr : 0 < r) (m k : ℕ) :
    (X^r * normalized l r m).coeff k = (number l r (r+m) k : ℝ) := by
  induction m generalizing k with
  | zero =>
    simp only [normalized,row,mul_one,coeff_X_pow,add_zero,initial hl]
    split <;> simp
  | succ m ih =>
    cases k with
    | zero =>
      rw [coeff_X_pow_mul',ite_eq_right (by omega : ¬ r ≤ 0),← add_assoc,zero_blocks hl hr]
      simp
    | succ k =>
      rw [shifted_coeff hr,ih,ih,← add_assoc,recurrence hl hr (by omega)]
      push_cast
      ring

theorem normalized_ne (hl : 0 < l) (hr : 0 < r) (m : ℕ) :
    normalized l r m ≠ 0 := by
  obtain ⟨u,v,h,_⟩ := (lah_parameters hl hr).invariant m
  exact h.nonzero

theorem formula28 (hl : 0 < l) (hr : 0 < r) (hn : r ≤ n) :
    lahPolynomial l r n = X^r * normalized l r (n-r) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  have hd : (X^r * normalized l r m).natDegree = r+m := by
    rw [natDegree_mul (by simp) (normalized_ne hl hr m),natDegree_X_pow,normalized_degree hl hr]
  have hs := as_sum_range_C_mul_X_pow (X^r * normalized l r m)
  rw [hd] at hs
  simp_rw [coefficient hl hr] at hs
  exact hs.symm

end Lah
