import Super

noncomputable section
namespace ConeCount
open Finset


open Real

def factor (t : ℕ) (i : ℕ) : ℝ := 1+((t:ℝ)/(i+1))^2

theorem choose_prod (t n : ℕ) :
    ∏ i ∈ range n, (1+(t:ℝ)/(i+1)) = (↑((t+n).choose t):ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,ih,← Nat.add_assoc]
    have h := Nat.choose_mul_succ_eq (t+n) t
    rw [show t+n+1-t=n+1 by omega] at h
    have a : (↑((t+n).choose t):ℝ) * ((t:ℝ)+n+1) = ↑((t+n+1).choose t)*((n:ℝ)+1) :=
      by exact_mod_cast h
    field_simp
    linarith

theorem head_prod (t : ℕ) : ∏ i ∈ range t, factor t i ≤ exp (4*t) := by
  calc
    _ ≤ ∏ i ∈ range t, (1+(t:ℝ)/(i+1))^2 := by
      refine prod_le_prod₀ (fun _ _ => by unfold factor; positivity) (fun i _ => ?_)
      unfold factor
      nlinarith [show 0 ≤ (t:ℝ)/(i+1) by positivity]
    _ = (↑((t+t).choose t):ℝ)^2 := by rw [prod_pow,choose_prod]
    _ ≤ ((2:ℝ)^(t+t))^2 := by gcongr; exact_mod_cast Nat.choose_le_two_pow _ _
    _ ≤ (exp 1 ^ (t+t))^2 := by
      gcongr
      linarith [add_one_le_exp 1]
    _ = _ := by
      rw [← exp_natCast_mul,← exp_natCast_mul]
      push_cast
      ring_nf

theorem tail_prod (t : ℕ) (ht : 0 < t) (n : ℕ) :
    ∏ i ∈ range n, factor t (t+i) ≤ exp (t-(t:ℝ)^2/(t+n)) := by
  induction n with
  | zero => simp [show (t:ℝ)-(t:ℝ)^2/t=0 by field_simp; ring]
  | succ n ih =>
    rw [prod_range_succ]
    apply le_trans (mul_le_mul_of_nonneg_right ih (by unfold factor; positivity))
    unfold factor
    rw [add_comm 1]
    apply le_trans (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    push_cast
    rw [← add_assoc (t:ℝ) n 1]
    let A := (t:ℝ)+n
    have a : 0 < A := by unfold A; positivity
    change (t:ℝ)-(t:ℝ)^2/A + ((t:ℝ)/(A+1))^2 ≤ (t:ℝ)-(t:ℝ)^2/(A+1)
    field_simp
    nlinarith

theorem full_prod {t n : ℕ} (ht : 0 < t) (u : t ≤ n) :
    ∏ i ∈ range n, factor t i ≤ exp (5*t) := by
  rw [← Nat.add_sub_of_le u,prod_range_add]
  apply le_trans (mul_le_mul (head_prod t) (tail_prod t ht (n-t))
    (by exact prod_nonneg (fun _ _ => by unfold factor; positivity)) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith [show 0 ≤ (t:ℝ)^2/(t+↑(n-t)) by positivity]

theorem finite_geom {x : ℝ} (h : 0 < x) (n : ℕ) :
    ∑ j ∈ range n, exp (-x*j) ≤ 1+1/x-exp (-x*n)*(1+1/x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    apply le_trans (add_le_add ih le_rfl)
    have a : exp (-x*n) = exp (-x*(n+1))*exp x := by
      rw [← exp_add]; congr 1; ring
    rw [a]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp x) (exp_pos (-(x*(n+1)))).le]

end ConeCount
