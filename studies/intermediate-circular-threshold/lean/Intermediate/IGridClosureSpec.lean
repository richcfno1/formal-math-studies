import Intermediate.IGridScheduleSpec
import Intermediate.IGridClosure

namespace IGrid

/-- A closed circuit of 8T batches and physical period L. The functions
P k are permutations of the alphabet slots at the starts of the batches. -/
structure Circuit (m A B Q L T : Nat) (sp : Nat → Bool)
    (mask : Nat → Nat → Bool) (P : Nat → Nat → Nat) (batch : Nat → Nat) : Prop where
  zero : batch 0 = 0
  step : ∀ k, batch (k+1)=batch k+B+(sp k).toNat
  per : ∀ k, batch (k+8*T)=batch k+L
  rare : ∀ k, sp k=true → (k+1)%Q=0
  sper : ∀ k, sp (k+8*T)=sp k
  inj : ∀ k x y, x≤A → y≤A → P k x=P k y → x=y
  bound : ∀ k x, x≤A → P k x≤A
  ordinary : ∀ k x, sp k=false → P (k+1) x=P k (if mask k (x/6) then spin m x else x)
  extra : ∀ k x, sp k=true → P (k+1) x=P k (spin m (seamPerm m A x))
  pper : ∀ k, P (k+8*T)=P k

end IGrid
