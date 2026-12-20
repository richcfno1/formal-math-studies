import Intermediate.IGridTokenOrdinary

namespace IGrid

def weight (mask : Nat → Nat → Bool) (u k : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => weight mask u k d + (if mask (k+d) u then 1 else 0)

structure Guards (m A : Nat) (mask : Nat → Nat → Bool) : Prop where
  evens : ∀ k u, u < m → u%2 = 0 → mask k u = true
  four : ∀ k u, u=1 ∨ u=2*(m/4)+1 → mask k u = decide ((k+3)%4 ≠ 0)
  guard : ∀ d, 0 < d → d < 64*A → ∃ u, u < m ∧ ∀ k, (weight mask u k d)%4 ≠ 0

end IGrid
