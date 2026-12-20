import Limit.Uniform.Build
import Limit.Uniform.C5
import Limit.Uniform.C6
import Limit.Uniform.C7
import Limit.Uniform.C8
import Limit.Uniform.C9
import Limit.Uniform.C10
import Limit.Uniform.C11
import Limit.Uniform.C12
import Limit.Uniform.C13
import Limit.Uniform.C14
import Limit.Uniform.C15
import Limit.Uniform.C16
import Limit.Uniform.C17
import Limit.Uniform.C18
import Limit.Uniform.C19
import Limit.Uniform.C20
import Limit.Uniform.C21
import Limit.Uniform.C22
import Limit.Uniform.C23
import Limit.Uniform.C24
import Limit.Uniform.C25
import Limit.Uniform.C26

/-!
# Short extremal periods on five through twenty-six letters

Each finite certificate supplies substitution data and planes of bits.
The Lean kernel checks them against the recurrence for the decoded word,
the local period tests, and the synchronization and conjugacy conditions.
The general proof then iterates the substitution without a bound.
-/

namespace Uniform

theorem all_cases (n : Nat) (lo : 5 ≤ n) (hi : n ≤ 26) : LimitWords.Circles n := by
  have cases_n : n = 5 ∨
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
      n = 26 := by omega
  rcases cases_n with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Config.result checked5 (by decide)
  · exact Config.result checked6 (by decide)
  · exact Config.result checked7 (by decide)
  · exact Config.result checked8 (by decide)
  · exact Config.result checked9 (by decide)
  · exact Config.result checked10 (by decide)
  · exact Config.result checked11 (by decide)
  · exact Config.result checked12 (by decide)
  · exact Config.result checked13 (by decide)
  · exact Config.result checked14 (by decide)
  · exact Config.result checked15 (by decide)
  · exact Config.result checked16 (by decide)
  · exact Config.result checked17 (by decide)
  · exact Config.result checked18 (by decide)
  · exact Config.result checked19 (by decide)
  · exact Config.result checked20 (by decide)
  · exact Config.result checked21 (by decide)
  · exact Config.result checked22 (by decide)
  · exact Config.result checked23 (by decide)
  · exact Config.result checked24 (by decide)
  · exact Config.result checked25 (by decide)
  · exact Config.result checked26 (by decide)

end Uniform
