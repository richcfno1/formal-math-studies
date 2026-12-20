import Intermediate.IGridGuards

namespace IGrid

/-- The batch masks for a tiling with Q batches per tile. `specialII i`
refers to tile i. All groups outside the working range are held constant. -/
structure Schedule (m A Q : Nat) (specialII : Nat → Bool)
    (w : Nat → Fin (4*A+2)) (mask : Nat → Nat → Bool) : Prop extends Guards m A mask where
  top : ∀ k, mask k (m-1) = true
  outside : ∀ k l j, m ≤ j → mask k j = mask l j
  mark : ∀ k, mask k 3 = decide ((k+1+2)%16 ≠ 0)
  recover : ∀ a b, (∀ j, j < 8 → mask (8*a+j) = mask (8*b+j)) → w a = w b
  last : ∀ k, (k+1)%Q = 0 → ∀ j, mask k j = true
  net : ∀ i j, (weight mask j (i*Q) Q)%4 = if j=5 ∧ specialII i=true then 3 else 0
  per : ∀ J T, J*Q=8*T → (∀ i, specialII (i+J)=specialII i) → (∀ i, w (i+T)=w i) →
    ∀ k, mask (k+J*Q)=mask k

end IGrid
