import Chunks
namespace Trail
noncomputable section
open Nat
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000

theorem sq : Squarefree (2310:ℕ) := by
  rw [squarefree_iff_nodup_primeFactorsList (by decide)]
  decide +kernel

theorem largest : Largest 2310 11 := by
  have h : (2310:ℕ).primeFactors = {2,3,5,7,11} := by decide +kernel
  simp only [Largest,h,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · decide
  · intro q hq;omega

theorem actual : σ 11 (2310^2309) = 25700 := by
  rw [show (2310:ℕ)=11*210 by decide,mul_pow,shift (by decide) (by positivity),
    total_eq (by decide) 13 _ (by decide +kernel)]
  decide +kernel

theorem counter : α 2310 2309 = 2569 := by
  rw [gap (by decide) sq largest,actual]

theorem example26 : η 2310 2309 = 2 ∧ len 2310 2309 = 1 := by
  rw [η,counter]
  decide +kernel

def conjecture26 := ∀ b k : ℕ, 1<b → Squarefree b → 0<k → η b k ≤ len b k

theorem refutation : ¬conjecture26 := by
  intro h
  have u := h 2310 2309 (by decide) sq (by decide)
  rw [example26.1,example26.2] at u
  omega

end
end Trail
