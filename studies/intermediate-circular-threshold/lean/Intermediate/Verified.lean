import Intermediate.Binary
import Intermediate.Ternary
import Circular.Threshold
import Intermediate.IGridAll
import Intermediate.Data.V4
import Intermediate.Data.V5
import Intermediate.Data.V6
import Intermediate.Data.V7
import Intermediate.Data.V8
import Intermediate.Data.V9
import Intermediate.Data.V10
import Intermediate.Data.V11
import Intermediate.Data.V12
import Intermediate.Data.V13
import Intermediate.Data.V14
import Intermediate.Data.V15
import Intermediate.Data.V16
import Intermediate.Data.V17
import Intermediate.Data.V18
import Intermediate.Data.V19
import Intermediate.Data.V20
import Intermediate.Data.V21
import Intermediate.Data.V22
import Intermediate.Data.V23
import Intermediate.Data.V24
import Intermediate.Data.V25
import Intermediate.Data.V26
import Intermediate.Data.V27
import Intermediate.Data.V28
import Intermediate.Data.V29
import Intermediate.Data.V30
import Intermediate.Data.V31
import Intermediate.Data.V32
import Intermediate.Data.V33
import Intermediate.Data.V34
import Intermediate.Data.V35
import Intermediate.Data.V36
import Intermediate.Data.V37
import Intermediate.Data.V38
import Intermediate.Data.V39
import Intermediate.Data.V40
import Intermediate.Data.V41
import Intermediate.Data.V42
import Intermediate.Data.V43
import Intermediate.Data.V44
import Intermediate.Data.V45
import Intermediate.Data.V46
import Intermediate.Data.V47
import Intermediate.Data.V48
import Intermediate.Data.V49
import Intermediate.Data.V50

/-!
The intermediate threshold. All bounds use one circumference cutoff per
alphabet, with no restrictions on lengths above that cutoff.
-/

namespace Intermediate
open Threshold

set_option maxHeartbeats 3000000 in
theorem constructed (n : Nat) (lo : 3 ≤ n) :
    Upper n (num n) (den n) := by
  by_cases large : 51 ≤ n
  · have a : num n = n := by unfold num; split <;> first | omega | split <;> omega
    have b : den n = n-1 := by unfold den; split <;> first | omega | split <;> first | omega | split <;> omega
    rw [a,b]; exact IGrid.from51 n large
  have : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 49 ∨ n = 50 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Ternary.upper
  · exact Variable.V4.upper
  · exact Variable.V5.upper
  · exact Variable.V6.upper
  · exact Variable.V7.upper
  · exact Variable.V8.upper
  · exact Variable.V9.upper
  · exact Variable.V10.upper
  · exact Variable.V11.upper
  · exact Variable.V12.upper
  · exact Variable.V13.upper
  · exact Variable.V14.upper
  · exact Variable.V15.upper
  · exact Variable.V16.upper
  · exact Variable.V17.upper
  · exact Variable.V18.upper
  · exact Variable.V19.upper
  · exact Variable.V20.upper
  · exact Variable.V21.upper
  · exact Variable.V22.upper
  · exact Variable.V23.upper
  · exact Variable.V24.upper
  · exact Variable.V25.upper
  · exact Variable.V26.upper
  · exact Variable.V27.upper
  · exact Variable.V28.upper
  · exact Variable.V29.upper
  · exact Variable.V30.upper
  · exact Variable.V31.upper
  · exact Variable.V32.upper
  · exact Variable.V33.upper
  · exact Variable.V34.upper
  · exact Variable.V35.upper
  · exact Variable.V36.upper
  · exact Variable.V37.upper
  · exact Variable.V38.upper
  · exact Variable.V39.upper
  · exact Variable.V40.upper
  · exact Variable.V41.upper
  · exact Variable.V42.upper
  · exact Variable.V43.upper
  · exact Variable.V44.upper
  · exact Variable.V45.upper
  · exact Variable.V46.upper
  · exact Variable.V47.upper
  · exact Variable.V48.upper
  · exact Variable.V49.upper
  · exact Variable.V50.upper

theorem endpoint (n : Nat) (lo : 2 ≤ n) :
    Upper n (if n = 2 then 7 else num n) (if n = 2 then 3 else den n) := by
  by_cases h : n = 2
  · subst n; exact Binary.upper
  rw [ite_eq_right h,ite_eq_right h]
  exact constructed n (by omega)

end Intermediate
