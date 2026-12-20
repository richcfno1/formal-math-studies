import Blocks
import Stability

noncomputable section
namespace Twos
open scoped Classical


/-- Zhang, INTEGERS 24 (2024), A109, p. 2, Conjecture 2. -/
def conjecture_two : Prop :=
  ∀ m r : ℕ, 1 ≤ r →
    cost (2^m*6^r) = m+3*r ∧ cost (2^m*10^r) = m+4*r

theorem six_bound (m r : ℕ) (h : 1 ≤ r) :
    cost (2^m*6^r)+r/16 ≤ m+3*r := by
  have hp : Pack r 0 (r/16) := ⟨r/16,0,0,0,by omega,by omega,by omega⟩
  simpa using mixed m hp (by omega)

theorem ten_bound (m r : ℕ) (h : 1 ≤ r) :
    cost (2^m*10^r)+r/10 ≤ m+4*r := by
  have hp : Pack 0 r (r/10) := ⟨0,r/10,0,0,by omega,by omega,by omega⟩
  simpa using mixed m hp (by omega)

theorem six_strict (m r : ℕ) (h : 16 ≤ r) :
    cost (2^m*6^r) < m+3*r := by
  have := six_bound m r (by omega)
  omega

theorem ten_strict (m r : ℕ) (h : 10 ≤ r) :
    cost (2^m*10^r) < m+4*r := by
  have := ten_bound m r (by omega)
  omega

theorem both_false (m : ℕ) :
    (¬ ∀ r : ℕ, 1 ≤ r → cost (2^m*6^r) = m+3*r) ∧
    (¬ ∀ r : ℕ, 1 ≤ r → cost (2^m*10^r) = m+4*r) :=
  ⟨fun h => (six_strict m 16 le_rfl).ne (h 16 (by decide)),
   fun h => (ten_strict m 10 le_rfl).ne (h 10 (by decide))⟩

theorem refutation : ¬ conjecture_two :=
  fun h => (both_false 0).1 (fun r hr => (h 0 r hr).1)

end Twos
