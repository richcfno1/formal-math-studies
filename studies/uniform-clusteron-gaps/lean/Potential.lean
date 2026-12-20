import Bridge

open Finset
namespace Clusteron
noncomputable section

theorem V_closed {n : ℕ} (hn : 2 ≤ n) (y : ℤ) :
    V n y = (lin y)⁻¹ ^ (n-1) := by
  have ht : lin y^(n-1) * V n y - 1 = 0 := by
    apply separation
    · have hA := A_near (y := y) (S := fun k => 0 < k) n 0 (by intros;omega)
      rw [add_zero,Near] at hA
      have h := tiny_add hA (tiny_pos n y)
      convert h using 1
      unfold V
      ring
    · have hA := A_near (y := y) (S := fun k => k < 0) n (-(n:ℤ)) (by intros;omega)
      rw [← sub_eq_add_neg,Near] at hA
      have h := tiny_add hA (tiny_neg (tiny_negTail n y))
      convert h using 1
      rw [V_neg hn]
      ring
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp ht)

theorem simple_sum {n : ℕ} (hn : 2 ≤ n) :
    ∑ r ∈ Ico 1 n, atom n 1 r = (lin 0)⁻¹ ^ (n-1) - (lin 1)⁻¹ ^ (n-1) := by
  let a := (lin 0)⁻¹
  let b := (lin 1)⁻¹
  have hab : a-b = a*b := by
    have h := (resolvent 0).diff 0 1
    simpa [a,b,w] using h
  let g (r : ℕ) := -(b^(r-1) * a^(n-r))
  calc
    _ = ∑ r ∈ Ico 1 n, (g (r+1)-g r) := by
      refine sum_congr rfl fun r hr => ?_
      rw [mem_Ico] at hr
      rw [atom,sub_self]
      change b^r * a^(n-r) = _
      calc
        _ = b^(r-1) * a^(n-(r+1)) * (a*b) := by
          have ha : a^(n-r) = a^(n-(r+1))*a := by rw [← pow_succ];congr 1;omega
          have hb : b^r = b^(r-1)*b := by rw [← pow_succ,Nat.sub_add_cancel hr.1]
          rw [ha,hb]
          ring
        _ = _ := by
          rw [← hab]
          unfold g
          rw [Nat.add_sub_cancel,
            show a^(n-r) = a^(n-(r+1))*a by rw [← pow_succ];congr 1;omega,
            show b^r = b^(r-1)*b by rw [← pow_succ,Nat.sub_add_cancel hr.1]]
          ring
    _ = _ := by
      rw [sum_Ico_sub g (by omega)]
      simp only [g,a,b,Nat.sub_self,pow_zero,mul_one,one_mul]
      ring

end
end Clusteron
