import Sound
import Certificate

namespace Pyramid
noncomputable section
open scoped Classical

set_option maxHeartbeats 1000000

def sides (n k l : ℕ) : Board :=
  (tri n 0).filter fun p => (p.1 ≠ 0 ∨ n-k ≤ p.2) ∧ (p.2 ≠ 0 ∨ n-l ≤ p.1)

def Conjecture1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ k : ℤ,
    ((0 ≤ 2*k ∧ 2*k ≤ (n : ℤ)) →
      grundy (tri n ((n : ℤ)-2*k).toNat) = if n % 2 = 1 then 0 else (2*k).toNat) ∧
    ((0 ≤ 2*k+1 ∧ 2*k+1 ≤ (n : ℤ)) →
      grundy (tri n ((n : ℤ)-2*k-1).toNat) = if n % 2 = 1 then 1 else (2*k).toNat)

def Conjecture3 : Prop :=
  ∀ n : ℕ, 2 < n → n % 2 = 0 → ∀ k : ℕ, k ≤ n-1 →
    grundy (sides n (n-1) k) = if k % 2 = 1 then k-1 else k+1

theorem one_removed {n : ℕ} (hn : 0 < n) :
    sides n (n-1) (n-1) = tri n 1 := by
  ext p
  rw [sides, Finset.mem_filter, mem_tri, mem_tri]
  unfold level
  omega

theorem rem_upper (g : ℕ) (hg : g ≤ 11) : Upper 14 g (rem g) := by
  induction g with
  | zero => exact upper_zero 14
  | succ g ih =>
    have h := ih (by omega)
    exact upper_step h (is_layer (c:=color g) h (classified ⟨g,hg⟩))

theorem all_layers (g : ℕ) (hg : g < 11) : Layer 14 g (color g) :=
  is_layer (c:=color g) (rem_upper g (by omega)) (classified ⟨g,hg⟩)

theorem layer_ten : Layer 14 10 (color 10) :=
  all_layers 10 (by decide)

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem board_one : board 14 268410880 = tri 14 1 := by decide +kernel

theorem board_two : board 14 268390400 = tri 14 2 := by decide +kernel

theorem witness_one : grundy (tri 14 1) = 10 := by
  rw [← board_one]
  exact ((layer_ten _).mp witnessBits).2.symm

theorem witness_two : grundy (tri 14 2) = 10 := by
  rw [← board_two]
  exact ((layer_ten _).mp otherBits).2.symm

theorem not_first_clause :
    grundy (tri 14 (14-2*6)) ≠ 2*6 := by
  rw [show 14-2*6 = 2 by decide,witness_two]; decide

theorem not_second_clause :
    grundy (tri 14 (14-2*6-1)) ≠ 2*6 := by
  rw [show 14-2*6-1 = 1 by decide,witness_one]; decide

theorem refute1 : ¬ Conjecture1 := by
  intro h
  exact not_second_clause ((h 14 (by decide) 6).2 (by decide))

theorem refute3 : ¬ Conjecture3 := by
  intro h
  have e := h 14 (by decide) (by decide) (14-1) (by decide)
  rw [one_removed (by decide), witness_one] at e
  exact absurd e (by decide)

end
end Pyramid
