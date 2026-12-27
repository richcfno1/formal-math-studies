import CapacityBoundary
import Integral

/-!
# Minimum degree and distance from bipartiteness

For d > 3/8 the exact attainable set and the minimum numbers of atoms
are determined by two distinct thresholds. Here d is attained, and r
is the undirected mass one must delete to leave bipartite support.
-/

namespace OddCut

open scoped Classical

def Minimal (S : ℕ → Prop) (k : ℕ) : Prop := S k ∧ ∀ n, S n → k ≤ n

/-- The complete joint profile for arbitrary and binary capacities. -/
theorem profile {d r : ℝ} (ht : 3 < 8*d) :
    Region d r ↔
      Minimal (At d r) (if r ≤ critical d ^ 2 then 5 else 6) ∧
      Minimal (BinaryAt d r) (if r ≤ cap d then 5 else 7) := by
  constructor
  · intro hr
    refine ⟨?_,binary_minimum ht hr⟩
    have hs : atomicSize d r = if r ≤ critical d ^ 2 then 5 else 6 := by
      have hp : 0 ≤ r := (sq_nonneg _).trans hr.2.1
      unfold atomicSize
      exact if_congr (fits_iff (by linarith) hp) rfl rfl
    rw [← hs]
    exact capacity_minimum ht hr
  · rintro ⟨⟨⟨w,A,h⟩,_⟩,_⟩
    exact necessary h ht

end OddCut
