import Intermediate.IGridGuards

namespace IGrid

/-- The smaller grids need flexible even groups. Groups zero and m−1
still advance at each transition, and neighbours never pause together. -/
structure MiniGuards (m A : Nat) (mask : Nat → Nat → Bool) : Prop where
  first : ∀ k, mask k 0 = true
  top : ∀ k, mask k (m-1) = true
  next : ∀ k u, u+1 < m → mask k u = true ∨ mask k (u+1) = true
  four : ∀ k u, u=1 ∨ u=6 → (weight mask u k 4)%4 ≠ 0
  guard : ∀ d, 0 < d → d < 50*A → ∃ u, u < m ∧ ∀ k, (weight mask u k d)%4 ≠ 0

structure MiniSchedule (m A Q : Nat) (specialII : Nat → Bool)
    (w : Nat → Fin (4*A+2)) (mask : Nat → Nat → Bool) : Prop extends MiniGuards m A mask where
  outside : ∀ k l j, m ≤ j → mask k j = mask l j
  mark : ∀ k, mask k 3 = decide ((k+1+2)%16 ≠ 0)
  recover : ∀ a b, (∀ j, j < 16 → mask (16*a+j) = mask (16*b+j)) → w a = w b
  last : ∀ k, (k+1)%Q = 0 → ∀ j, mask k j = true
  before : ∀ k, 0 < k → (k+1)%Q=0 → ∀ u, u<m →
    mask (k-1) u = decide (u ≠ 6 ∧ (u ≠ 8 ∨ A < 64))
  after : ∀ k, (k+1)%Q=0 → ∀ u, u<m → mask (k+1) u = true
  net : ∀ i j, (weight mask j (i*Q) Q)%4 = if j=5 ∧ specialII i=true then 3 else 0
  per : ∀ J T, J*Q=16*T → (∀ i, specialII (i+J)=specialII i) → (∀ i, w (i+T)=w i) →
    ∀ k, mask (k+J*Q)=mask k

end IGrid
