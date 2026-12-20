import Hyper

noncomputable section
namespace ExtendedBell
open Finset


variable {K L : Params} {a b i j n : ℕ}

theorem ker_zero (K : Params) (x : ℕ) : ker K 0 x = 1 := by
  have a := Q_pos K x
  simp [ker,Q_zero,a.ne']

theorem ker_symm (K : Params) (x y : ℕ) : ker K x y = ker K y x := by
  rw [ker,ker,add_comm,mul_comm]

theorem first (K : Params) : B K 1 = 1 := by
  simpa [ker_zero,initial] using recursion K 0

theorem second (K : Params) : B K 2 = 1+ker K 1 1 := by
  simpa [sum_range_succ,ker_zero,initial,first] using recursion K 1

theorem third (K : Params) : B K 3 = 1+2*ker K 1 2+ker K 1 2*B K 2 := by
  simpa [sum_range_succ,ker_zero,initial,first,ker_symm K 2 1] using recursion K 2

theorem B_pos (K : Params) (n : ℕ) : 0 < B K n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => rw [initial]; exact one_pos
    | succ n =>
      rw [recursion]
      apply sum_pos _ (nonempty_range_iff.mpr (by omega))
      intro j hj
      have := ih j (mem_range.mp hj)
      have := ker_pos K j (n-j+1)
      have := Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj))
      positivity

def V (K : Params) (n : ℕ) : ℚ := (Q K n:ℚ) / (Q K 1:ℚ)^n

theorem V_pos (K : Params) (n : ℕ) : 0 < V K n := by
  have := Q_pos K n
  have := Q_pos K 1
  unfold V
  positivity

theorem kernel (K : Params) (x y : ℕ) :
    ker K x y = V K (x+y) / (V K x * V K y) := by
  have := Q_pos K 1
  unfold ker V
  rw [pow_add]
  field_simp

def part (K : Params) (n j : ℕ) : ℚ :=
  (n.choose (j+1):ℚ) * B K (j+1) / (V K (j+1) * V K (n-j))

theorem triangular (K : Params) (n : ℕ) :
    B K (n+1) = V K (n+1) * (∑ j ∈ range n, part K n j) + 1 := by
  rw [recursion,sum_range_succ',mul_sum]
  simp only [Nat.choose_zero_right,Nat.cast_one,ker_zero,initial,one_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [kernel,show j+1+(n-(j+1)+1)=n+1 by omega,show n-(j+1)+1=n-j by omega,part]
  ring

theorem part_sum (K : Params) (h : 0 < n) : 0 < ∑ j ∈ range n, part K n j := by
  apply sum_pos _ (nonempty_range_iff.mpr h.ne')
  intro j hj
  have := Nat.choose_pos (show j+1 ≤ n from mem_range.mp hj)
  have := B_pos K (j+1)
  have := V_pos K (j+1)
  have := V_pos K (n-j)
  unfold part
  positivity

theorem determines (h : B K = B L) : V K = V L := by
  funext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [V,Q_zero]
    | succ n =>
      by_cases w : n = 0
      · subst n
        simp [V,(Q_pos K 1).ne',(Q_pos L 1).ne']
      have a : (∑ i ∈ range n, part K n i) = ∑ i ∈ range n, part L n i := by
        apply sum_congr rfl
        intro i hi
        have := mem_range.mp hi
        rw [part,part,h,ih (i+1) (by omega),ih (n-i) (by omega)]
      have t := triangular K n
      rw [h,triangular L n,a] at t
      exact mul_right_cancel₀ (part_sum L (by omega)).ne' (add_right_cancel t.symm)

end ExtendedBell
