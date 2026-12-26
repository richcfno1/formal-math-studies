import TreeEntropy
import Power

/-! The stationary walk keeps isolated vertices fixed. Its stationary
weights below have total mass p, so the estimates need no min-degree bound. -/

namespace Theta
noncomputable section

variable {V : Type} [Fintype V]

def stat (W : Host V) (f : V → ℝ) := avg fun x => deg W x * f x

def trans (W : Host V) (f : V → ℝ) (x : V) :=
  if deg W x = 0 then f x else step W f x / deg W x

def chain (W : Host V) : ℕ → (V → ℝ) → V → ℝ
  | 0, f => f
  | n+1, f => trans W (chain W n f)

def normSq (W : Host V) (f : V → ℝ) := stat W (fun x => f x ^ 2)

end
end Theta
