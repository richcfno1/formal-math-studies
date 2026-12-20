import Arithmetic
import Step
import Parity
import Small
import Forbidden

namespace GP

theorem raiseLimit {n k : ℤ} {q r : ℕ} (hr : r ≤ q) (h : Realizes n k r) :
    Realizes n k q := by
  obtain ⟨x,y,p,t,b,d⟩ := h
  exact ⟨x,y,p,t,fun i => by have := b i; omega,d⟩

theorem four {n k : ℤ} (h : Realizes n k 4) (f : ¬ Realizes n k 3) : Optimum n k 4 := by
  refine ⟨equivalent.mpr h,?_⟩
  intro r hr
  by_contra w
  exact f (raiseLimit (by omega) (equivalent.mp hr))

theorem ternary {n k : ℤ} (hn : 3 ≤ n) (hk : 1 ≤ k) (r : 2*k < n)
    (h : ¬(n=3 ∧ k=1 ∨ n=6 ∧ k=2)) (b : ¬(n%2=0 ∧ k%2=1)) : Realizes n k 3 := by
  by_cases a : k=2
  · subst k
    exact stepTwo n (by omega) (by omega)
  by_cases c : 2*k+1=n
  · exact reflected n k (by omega) c
  by_cases d : n < 54
  · exact small n k hn d hk (by omega) a
  exact phase (by omega) (large (by omega) hk (by omega) a b)

theorem classification {n k : ℤ} (hn : 3 ≤ n) (hk : 1 ≤ k) (r : 2*k < n) :
    Optimum n k (predicted n k) := by
  unfold predicted
  split
  · rename_i z
    rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact four tiny forbidThree
    exact four other forbidSix
  rename_i z
  split
  · rename_i b
    exact ⟨equivalent.mpr (bipartite b.1 b.2),fun _ h => data (equivalent.mp h)⟩
  rename_i b
  refine ⟨equivalent.mpr (ternary hn hk r z b),?_⟩
  intro q h
  by_contra f
  exact b (binary (raiseLimit (by omega) (equivalent.mp h)) hn hk)

theorem solution : Conjecture41 := fun _ _ hn hk r => classification hn hk r

end GP
