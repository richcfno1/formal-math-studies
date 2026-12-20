import Table
open Finset
namespace GraphBell
noncomputable section

theorem shift0 (n : ℕ) : a n = total n W0 := by
  have h : (fun _ _ _ => (1:ℝ)) = W0 := by
    funext x y z
    cases x <;> cases y <;> cases z <;> rfl
  rw [actual,h]

theorem shift1 (n : ℕ) : a (n+1) = total n W1 := by
  rw [show n+1 = n+1+0 by omega]
  rw [Nat.add_zero,shift0,transfer,T0]

theorem shift2 (n : ℕ) : a (n+2) = total n W2 := by
  rw [show n+2 = n+1+1 by omega]
  rw [shift1,transfer,T1]

theorem shift3 (n : ℕ) : a (n+3) = total n W3 := by
  rw [show n+3 = n+1+2 by omega]
  rw [shift2,transfer,T2]

theorem shift4 (n : ℕ) : a (n+4) = total n W4 := by
  rw [show n+4 = n+1+3 by omega]
  rw [shift3,transfer,T3]

theorem shift5 (n : ℕ) : a (n+5) = total n W5 := by
  rw [show n+5 = n+1+4 by omega]
  rw [shift4,transfer,T4]

theorem shift6 (n : ℕ) : a (n+6) = total n W6 := by
  rw [show n+6 = n+1+5 by omega]
  rw [shift5,transfer,T5]

theorem shift7 (n : ℕ) : a (n+7) = total n W7 := by
  rw [show n+7 = n+1+6 by omega]
  rw [shift6,transfer,T6]

theorem shift8 (n : ℕ) : a (n+8) = total n W8 := by
  rw [show n+8 = n+1+7 by omega]
  rw [shift7,transfer,T7]

theorem recurrence (n : ℕ) :
    a (n+8) + 3*a (n+1) + a n =
      a (n+7) + 2*a (n+6) + a (n+5) + 5*a (n+4) + 5*a (n+3) := by
  rw [shift8,shift1,shift0,shift7,shift6,shift5,shift4,shift3]
  simp only [total,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => balance _ _ _

theorem init0 : a 0 = 1 := by
  rw [shift0,start]
  rfl

theorem init1 : a 1 = 1 := by
  rw [show a 1 = a (0+1) from rfl,shift1,start]
  rfl

theorem init2 : a 2 = 2 := by
  rw [show a 2 = a (0+2) from rfl,shift2,start]
  rfl

theorem init3 : a 3 = 5 := by
  rw [show a 3 = a (0+3) from rfl,shift3,start]
  rfl

theorem init4 : a 4 = 15 := by
  rw [show a 4 = a (0+4) from rfl,shift4,start]
  rfl

theorem init5 : a 5 = 37 := by
  rw [show a 5 = a (0+5) from rfl,shift5,start]
  rfl

theorem init6 : a 6 = 87 := by
  rw [show a 6 = a (0+6) from rfl,shift6,start]
  rfl

theorem init7 : a 7 = 208 := by
  rw [show a 7 = a (0+7) from rfl,shift7,start]
  rfl

theorem init8 : a 8 = 515 := by
  rw [show a 8 = a (0+8) from rfl,shift8,start]
  rfl

end
end GraphBell
