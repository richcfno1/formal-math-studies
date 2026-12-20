import Growth.Small
import Growth.Large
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

/-! All alphabet sizes in Ochem's Conjecture 4.4. -/
namespace Growth

set_option maxHeartbeats 4000000 in
theorem letters (n : Nat) (lo : 5 ≤ n) (hi : n ≤ 44) : Exponential n := by
  have casesN : n = 5 ∨
    n = 6 ∨
    n = 7 ∨
    n = 8 ∨
    n = 9 ∨
    n = 10 ∨
    n = 11 ∨
    n = 12 ∨
    n = 13 ∨
    n = 14 ∨
    n = 15 ∨
    n = 16 ∨
    n = 17 ∨
    n = 18 ∨
    n = 19 ∨
    n = 20 ∨
    n = 21 ∨
    n = 22 ∨
    n = 23 ∨
    n = 24 ∨
    n = 25 ∨
    n = 26 ∨
    n = 27 ∨
    n = 28 ∨
    n = 29 ∨
    n = 30 ∨
    n = 31 ∨
    n = 32 ∨
    n = 33 ∨
    n = 34 ∨
    n = 35 ∨
    n = 36 ∨
    n = 37 ∨
    n = 38 ∨
    n = 39 ∨
    n = 40 ∨
    n = 41 ∨
    n = 42 ∨
    n = 43 ∨
    n = 44 := by omega
  rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Small.small Variable.V5.ready rfl rfl
  · exact Small.small Variable.V6.ready rfl rfl
  · exact Small.small Variable.V7.ready rfl rfl
  · exact Small.small Variable.V8.ready rfl rfl
  · exact Small.small Variable.V9.ready rfl rfl
  · exact Small.small Variable.V10.ready rfl rfl
  · exact Small.small Variable.V11.ready rfl rfl
  · exact Small.small Variable.V12.ready rfl rfl
  · exact Small.small Variable.V13.ready rfl rfl
  · exact Small.small Variable.V14.ready rfl rfl
  · exact Small.small Variable.V15.ready rfl rfl
  · exact Small.small Variable.V16.ready rfl rfl
  · exact Small.middle Variable.V17.ready
  · exact Small.middle Variable.V18.ready
  · exact Small.middle Variable.V19.ready
  · exact Small.middle Variable.V20.ready
  · exact Small.middle Variable.V21.ready
  · exact Small.middle Variable.V22.ready
  · exact Small.middle Variable.V23.ready
  · exact Small.middle Variable.V24.ready
  · exact Small.middle Variable.V25.ready
  · exact Small.middle Variable.V26.ready
  · exact Small.middle Variable.V27.ready
  · exact Small.middle Variable.V28.ready
  · exact Small.middle Variable.V29.ready
  · exact Small.middle Variable.V30.ready
  · exact Small.middle Variable.V31.ready
  · exact Small.middle Variable.V32.ready
  · exact Small.middle Variable.V33.ready
  · exact Small.middle Variable.V34.ready
  · exact Small.middle Variable.V35.ready
  · exact Small.middle Variable.V36.ready
  · exact Small.middle Variable.V37.ready
  · exact Small.middle Variable.V38.ready
  · exact Small.middle Variable.V39.ready
  · exact Small.middle Variable.V40.ready
  · exact Small.middle Variable.V41.ready
  · exact Small.middle Variable.V42.ready
  · exact Small.middle Variable.V43.ready
  · exact Small.middle Variable.V44.ready

theorem ochem : Ochem := by
  intro n hn
  by_cases big : 45 ≤ n
  · exact Large.large n big
  · exact letters n hn (by omega)

/-- The statement unfolded to finite lists, ordinary factors and least periods.
The scale D may depend on the alphabet but is fixed before the length N. -/
theorem journal (n : Nat) (hn : 5 ≤ n) :
    ∃ D : Nat, 0 < D ∧ ∀ N : Nat,
      ∃ f : Fin (2^(N/D)) → List (Fin n),
      (∀ i, (f i).length = N ∧
        ∀ x, Original.Factor x (f i) → 0 < x.length →
          ∀ p, Original.LeastPeriod x p → (n-1)*x.length ≤ n*p) ∧
      ∀ i j, f i = f j → i = j :=
  ochem n hn

end Growth
