import Binomial

namespace Lid
noncomputable section
open Finset
variable {S L : Finset ℕ} {a : ℕ → ℕ} {m n k i j x y : ℕ}

def Conjecture28 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ a : ℕ → ℕ, Source ((Icc 1 k).erase (k-1)) a →
    ∀ n : ℕ, k+1 < n → a (n+1) = a n + a (n-k)

theorem journal : Conjecture28 :=
  fun _ h _ p _ t => recurrence p h (by omega)

theorem normal_form (p : Source (band k 1) a) (hk : 2≤k) (x : ℕ) :
    Legal (band k 1) x (select a x x) ∧ (∑ i ∈ select a x x, a i)=x ∧
      ∀ m L, Normal k m L → (∑ i ∈ L,a i)=x → L=select a x x := by
  have h : x<a (x+1) := lt_of_lt_of_le (by omega : x<x+1) (index_le p (by omega))
  obtain ⟨u,v⟩ := greedy p hk h
  refine ⟨legal u,v,?_⟩
  intro m L w z
  obtain ⟨r,t⟩ := recover p hk w
  rw [z] at t r
  rw [← t]
  rcases le_total m x with e|e
  · exact (stable p e r).symm
  exact stable p e h

end
end Lid
