import Basis
import Mathlib.Tactic.LinearCombination

namespace Bins
noncomputable section
open Finset Filter Topology
variable {n m i j k : ℕ} {x y t B : ℝ}

theorem tangent (x y : ℝ) : (x-y)^4 ≤ 16*x^4 - (32*y^3)*(x-y) := by
  have u : (x-y)^4 ≤ 8*(x^4+y^4) := by
    have r : (x-y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x+y)]
    have t := pow_le_pow_left₀ (sq_nonneg _) r 2
    linarith [sq_nonneg (x^2-y^2)]
  have d := mul_nonneg (sq_nonneg (x-y)) (add_nonneg (sq_nonneg (x+y)) (show 0≤2*y^2 by positivity))
  linarith

theorem shift (n m : ℕ) (c : ℝ) :
    Q n m * Z n m ≤ 16 * total n m (fun i => ((i:ℝ)-c)^4) := by
  rw [tq]
  have h (i : ℕ) (_ : i≤m) := tangent ((i:ℝ)-c) (mean n m-c)
  simp only [sub_sub_sub_cancel_right] at h
  have e := mono (n:=n) h
  rw [total_sub,scale,scale,center,mul_zero,sub_zero] at e
  exact e

theorem second (n m : ℕ) (f : ℕ → ℝ) (h : ∀ i, 0≤f i) :
    0≤total n m f := sum_nonneg (fun i _ => mul_nonneg (wn n i) (h i))

theorem longer (b : m≤k) (n : ℕ) (f : ℕ → ℝ) (h : ∀ i, 0≤f i) :
    total n m f ≤ total n k f :=
  sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ b))
    (fun i _ _ => mul_nonneg (wn n i) (h i))

theorem reflect (n : ℕ) (f : ℕ → ℝ) :
    total n n (fun i => f (n-i)) = total n n f := by
  unfold total
  conv => rhs; rw [← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  simp [w,Nat.choose_symm (show i≤n by omega)]

theorem fold (b : n≤2*m+1) (f : ℕ → ℝ) (h : ∀ i, 0≤f i)
    (g : ∀ i, i≤n → f (n-i)=f i) :
    total n n f ≤ 2 * total n m f := by
  let l := fun i => if i≤m then f i else 0
  have t : total n n l ≤ total n m f := by
    by_cases u : n≤m
    · exact le_trans (mono (by intro i v;simp [l,v.trans u])) (longer u n f h)
    apply le_of_eq
    unfold total
    symm
    rw [sum_congr (s₁:=range (m+1)) (s₂:=range (m+1)) rfl
      (g:=fun i => w n i*l i) (by intro i v;rw [mem_range] at v;simp [l,show i≤m by omega])]
    exact sum_subset (range_mono (by omega)) (by
      intro i _ v
      rw [mem_range] at v
      simp [l,show ¬i≤m by omega])
  have s : total n n f ≤ total n n (fun i => l i + l (n-i)) := by
    apply mono
    intro i v
    unfold l
    rw [g i v]
    split_ifs <;> first | omega | linarith [h i]
  rw [total_add,reflect] at s
  linarith

end
end Bins
