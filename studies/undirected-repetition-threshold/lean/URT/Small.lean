import URT.Small.Word
import URT.Small.C4
import URT.Small.C5
import URT.Small.C6
import URT.Small.C7
import URT.Small.C8
import URT.Small.C9
import URT.Small.C10
import URT.Small.C11
import URT.Small.C12
import URT.Small.C13
import URT.Small.C14
import URT.Small.C15
import URT.Small.C16
import URT.Small.C17
import URT.Small.C18
import URT.Small.C19
import URT.Small.C20
import URT.Small.C21

namespace URT

/-- Currie and Mol, Theorem 5, for all eighteen listed alphabets. -/
theorem small_upper (k : Nat) (h : 4 ≤ k) (hk : k ≤ 21) : Upper k := by
  by_cases a : k=4
  · subst k; exact Small.Config.upper Small.checked4
  by_cases a : k=5
  · subst k; exact Small.Config.upper Small.checked5
  by_cases a : k=6
  · subst k; exact Small.Config.upper Small.checked6
  by_cases a : k=7
  · subst k; exact Small.Config.upper Small.checked7
  by_cases a : k=8
  · subst k; exact Small.Config.upper Small.checked8
  by_cases a : k=9
  · subst k; exact Small.Config.upper Small.checked9
  by_cases a : k=10
  · subst k; exact Small.Config.upper Small.checked10
  by_cases a : k=11
  · subst k; exact Small.Config.upper Small.checked11
  by_cases a : k=12
  · subst k; exact Small.Config.upper Small.checked12
  by_cases a : k=13
  · subst k; exact Small.Config.upper Small.checked13
  by_cases a : k=14
  · subst k; exact Small.Config.upper Small.checked14
  by_cases a : k=15
  · subst k; exact Small.Config.upper Small.checked15
  by_cases a : k=16
  · subst k; exact Small.Config.upper Small.checked16
  by_cases a : k=17
  · subst k; exact Small.Config.upper Small.checked17
  by_cases a : k=18
  · subst k; exact Small.Config.upper Small.checked18
  by_cases a : k=19
  · subst k; exact Small.Config.upper Small.checked19
  by_cases a : k=20
  · subst k; exact Small.Config.upper Small.checked20
  by_cases a : k=21
  · subst k; exact Small.Config.upper Small.checked21
  omega

end URT
