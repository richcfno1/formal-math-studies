import Strategy

namespace Amalgamation
open Multiset
noncomputable section
open scoped Classical

variable {n : ℕ}

theorem counterexample : P (four 3 3 5 1) := by
  apply sound (t:=strategy) checked
  · rw [heaps]; decide
  · rw [code_four]; exact root

theorem conjecture10_false : ¬ Conjecture10 :=
  fun h => counterexample (h 3 3 5 1 (by unfold Premise; decide))

theorem classify {a b c d : ℕ} (p : Premise a b c d)
    (u : (four a b c d).sum ≤ 28) :
    P (four a b c d) ↔ a=3 ∧ b=3 ∧ c=5 ∧ d=1 := by
  constructor
  · intro l
    by_contra h
    have hc : (four a b c d).card<32 := by
      rw [weight] at u
      rw [heaps]
      omega
    exact l (win_sound checked hc starts (others_complete p u h))
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact counterexample

theorem minimum {a b c d : ℕ} (p : Premise a b c d) (l : P (four a b c d)) :
    28 ≤ (four a b c d).sum := by
  by_contra! h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := (classify p h.le).mp l
  rw [weight] at h
  omega

theorem root_size : (four 3 3 5 1).sum = 28 ∧ (four 3 3 5 1).card = 12 ∧
    Valid (four 3 3 5 1) := by rw [weight,heaps]; exact ⟨rfl,rfl,four_valid⟩

theorem start_count : others.length = 910 := by decide +kernel
theorem first_count : (firsts (code (four 3 3 5 1))).length = 19 := by
  rw [code_four]
  decide +kernel

def rows : Tree → ℕ
  | .leaf => 0
  | .node l _ _ r => rows l + 1 + rows r
def replies : Tree → ℕ
  | .leaf => 0
  | .node l z _ r => replies l + (firsts z).length + replies r

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem row_count : rows strategy = 759 := by decide +kernel
theorem reply_count : replies strategy = 11148 := by decide +kernel

end
end Amalgamation
