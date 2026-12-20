import Four

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

theorem first_bound (hk : 7≤k) (h : m≤k+2) : chain k m<term k (m+2) := by
  by_cases l : m+2<k
  · rw [short_chain (by omega) (by omega),low l]
    omega
  rw [unroll (by omega),short_chain (by omega) (by omega)]
  have : m+2=k ∨ m+2=k+1 ∨ m=k ∨ m=k+1 ∨ m=k+2 := by omega
  rcases this with e|e|rfl|rfl|rfl
  · rw [e,k0 (by omega),low (by omega : m<k)]
    omega
  · rw [e,k1,low (by omega : m<k)]
    omega
  · rw [k0 (by omega),k2]
    omega
  · rw [k1,k3 (by omega)]
    omega
  rw [k2,k4 (by omega)]
  omega

theorem eight_chain (h : 11≤m) (t : m≤21) : chain 8 m<term 8 (m+2) := by
  interval_cases m <;> decide +kernel

theorem span (hk : 8≤k) (m : ℕ) : chain k m<term k (m+2) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m≤k+2
    · exact first_bound (by omega) h
    by_cases t : k=8 ∧ m≤21
    · obtain ⟨rfl,b⟩ := t
      exact eight_chain (by omega) b
    have j := four hk (by omega : 3≤m-k) (by omega)
    have d := ih (m-(k-2)) (by omega)
    rw [show m-(k-2)+2=m-k+4 by omega] at d
    unfold Four at j
    rw [unroll (by omega),step (by omega : k+2≤m+1),step (by omega : k+2≤m),
      show m+1-k=m-k+1 by omega]
    omega

end
end Lid
