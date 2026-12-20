import Charging

noncomputable section
namespace ConeCount
open Finset


open Real

variable {d x u : ℝ} {a n : ℕ} {e : Edge}

def field (n : ℕ) : Finset Edge := Ioc 0 n ×ˢ Ioc 0 n
def weight (d : ℝ) (e : Edge) := exp (-price d e)

theorem quartic (h : 0 ≤ x) :
    exp (-x) ≤ 1 / (1+x^2/16)^2 := by
  rw [exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have t := add_one_le_exp (x/4)
  have w : 1+x^2/16 ≤ exp (x/2) := by
    rw [show x/2=x/4+x/4 by ring,exp_add]
    nlinarith [mul_self_le_mul_self (show 0 ≤ x/4+1 by positivity) t]
  conv_rhs => rw [show x=x/2+x/2 by ring,exp_add]
  exact le_trans (le_of_eq (sq _)) (mul_self_le_mul_self (by positivity) w)

theorem telescoping (h : 0 < u) (n : ℕ) :
    (∑ i ∈ Ioc 0 n, (1:ℝ) / (1+u*i)^2)*u ≤ 1-1/(1+u*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _),add_mul,Nat.cast_succ]
    apply (add_le_add ih le_rfl).trans
    let A := 1+u*n
    have t : 0 < A := by unfold A; positivity
    rw [show 1+u*(n+1)=A+u by unfold A; ring]
    change 1-1/A+1/(A+u)^2*u ≤ 1-1/(A+u)
    field_simp
    nlinarith

theorem row_weight (hd : 0 < d) (ha : 0 < a) (n : ℕ) :
    ∑ i ∈ Ioc 0 n, weight d (a,i) ≤ (16/d^2)*(1/a) := by
  let u := d^2 * a /16
  have h : 0 < u := by unfold u; positivity
  calc
    _ ≤ ∑ i ∈ Ioc 0 n, (1:ℝ)/(1+u*i)^2 := by
      refine sum_le_sum (fun i _ => ?_)
      unfold weight
      apply (quartic (by unfold price; positivity : 0 ≤ price d (a,i))).trans
      have r : price d (a,i)^2/16 = u*i := by
        change (d * √((a:ℝ)*i))^2/16 = u*i
        rw [mul_pow,sq_sqrt (by positivity)]
        unfold u
        ring
      rw [r]
    _ ≤ _ := by
      apply le_of_mul_le_mul_right _ h
      apply (telescoping h n).trans
      rw [show 16/d^2*(1/(a:ℝ))*u = 1 by unfold u; field_simp]
      exact sub_le_self _ (by positivity)

theorem field_weight (hd : 0 < d) (n : ℕ) :
    ∑ e ∈ field n, weight d e ≤ 16/d^2 * sizeLog n := by
  rw [field,sum_product]
  calc
    _ ≤ ∑ a ∈ Ioc 0 n, (16/d^2)*(1/a) := by
      exact sum_le_sum (fun a h => row_weight hd (mem_Ioc.mp h).1 n)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((harmonic n).trans (potential_bound le_rfl)) (by positivity)

theorem partition_sum (hd : 0 < d) (n : ℕ) :
    ∑ S ∈ (field n).powerset, exp (-(∑ e ∈ S, price d e)) ≤ exp (16/d^2 * sizeLog n) := by
  have t (S : Finset Edge) : exp (-(∑ e ∈ S, price d e)) = ∏ e ∈ S, weight d e := by
    rw [← sum_neg_distrib,exp_sum]
    rfl
  simp_rw [t]
  rw [← prod_add_one]
  apply le_trans _ (exp_le_exp.mpr (field_weight hd n))
  rw [exp_sum]
  refine prod_le_prod₀ (fun e _ => ?_) (fun e _ => add_one_le_exp _)
  unfold weight
  positivity

end ConeCount
