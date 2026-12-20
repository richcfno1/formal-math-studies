import Diagonal
import Mathlib.RingTheory.PowerSeries.Basic

namespace Quadrant
noncomputable section
open Finset PowerSeries

abbrev Series := PowerSeries (Polynomial ℕ)

def F (l : ℕ) : Series := mk (A l)
def G (l : ℕ) : Series := mk (B l)
def D : Series := 1+X * G 0

def H (l : ℕ) : Series := ∑ i ∈ range (l+1), ↑(catalan i)*F (l-i)

theorem product_coeff (P V : ℕ → Polynomial ℕ) (s : ℕ) :
    coeff s (X * (mk P * mk V)) = cross P V s := by
  cases s with
  | zero => rw [coeff_zero_X_mul,cross,range_zero,sum_empty]
  | succ s =>
    rw [coeff_succ_X_mul,coeff_mul,cross,Nat.add_sub_cancel]
    simp only [coeff_mk]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P i * V j) _

theorem series_A (l : ℕ) :
    F (l+1) = H l + X*(F (l+1)*F 0) := by
  apply PowerSeries.ext
  intro s
  simp only [H,F,map_add,map_sum,coeff_natCast_mul,coeff_mk,product_coeff]
  exact a_step _ _

theorem series_B (l : ℕ) :
    G l = (∑ i ∈ range l, ↑(catalan i)*G (l-(i+1))) + D * F l := by
  rw [D,add_mul,one_mul,show X * G 0 * F l = X*(F l*G 0) by ring,
    add_comm (F l),← add_assoc]
  apply PowerSeries.ext
  intro s
  simp only [F,G,map_add,map_sum,coeff_natCast_mul,coeff_mk,product_coeff]
  exact b_step _ _

theorem star : D = 1+X*(F 0 * D) := by
  have e : G 0 = D * F 0 := by rw [series_B,range_zero,sum_empty,zero_add]
  calc
    D = 1+X*G 0 := rfl
    _ = _ := by rw [e,mul_comm D]

theorem star_mul (p : Series) : D*p = p + X * (F 0 * (D*p)) := by
  calc
    D*p = (1+X*(F 0 * D))*p := congrArg (· * p) star
    _ = _ := by ring

theorem expansion (l : ℕ) : F (l+1) = D*H l := by
  have e : D * F (l+1) = F (l+1) + X * (F 0 * (D*F (l+1))) := star_mul _
  have q : D * F (l+1) = D*H l + X * (F 0 * (D*F (l+1))) := by
    calc
      _ = D * (H l + X*(F (l+1)*F 0)) := congrArg (D * ·) (series_A l)
      _ = _ := by ring
  apply PowerSeries.ext
  intro s
  have eq := congrArg (coeff s) (e.symm.trans q)
  simp only [map_add] at eq
  exact add_right_cancel eq


theorem tail_sum (l : ℕ) :
    H l = (∑ i ∈ range l, ↑(catalan i)*F (l-i)) + (catalan l:Series)*F 0 := by
  rw [H,sum_range_succ,Nat.sub_self]

theorem transfer (l : ℕ) :
    D * F l = (catalan l:Series)*F 0 + X*(F 0 * F (l+1)) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    cases l with
    | zero =>
      rw [star_mul,expansion]
      simp [H]
    | succ l =>
      let W : Series := ∑ i ∈ range (l+1), ↑(catalan i)*F (l+1-i)
      have t : D*H l = (catalan (l+1):Series)*F 0 + X*(F 0*W) := by
        rw [H,mul_sum,cat,Nat.cast_sum,sum_mul]
        unfold W
        rw [mul_sum,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        rw [Nat.cast_mul,show l+1-i=l-i+1 by simp only [mem_range] at hi; omega,
          mul_left_comm D,ih (l-i) (by omega)]
        ring
      have e : H (l+1) = W + (catalan (l+1):Series)*F 0 := tail_sum _
      calc
        D*F (l+1) = D*((catalan (l+1):Series)*F 0 + X*(F 0*W)) := by rw [expansion l,t]
        _ = _ := by
          rw [mul_add,star_mul ((catalan (l+1):Series)*F 0), expansion (l+1),e]
          ring

theorem same_series (l : ℕ) : G l = F (l+1) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    have h : (∑ i ∈ range l, ↑(catalan i)*G (l-(i+1))) =
        ∑ i ∈ range l, ↑(catalan i)*F (l-i) := by
      apply sum_congr rfl
      intro i hi
      rw [ih (l-(i+1)) (by simp only [mem_range] at hi; omega),
        show l-(i+1)+1=l-i by simp only [mem_range] at hi; omega]
    calc
      G l = H l + X*(F (l+1)*F 0) := by
        rw [series_B,transfer,h,tail_sum,add_assoc,mul_comm (F (l+1))]
      _ = _ := (series_A l).symm

theorem same (l s : ℕ) : B l s = A (l+1) s := by
  have e := congrArg (coeff s) (same_series l)
  simpa only [F,G,coeff_mk] using e

end
end Quadrant
