import Initial

open Real MeasureTheory
noncomputable section
namespace Zhao

theorem sharp {A : ℕ → ℝ} (h : Source A) : StrictFrom (delta A 4) 3 := by
  intro n hn
  by_cases hh : n < 29
  · exact initial h hn hh
  · exact all_orders (k := 4) (j := 0) h (by decide) n (by omega)

theorem classification {A : ℕ → ℝ} (h : Source A) (N : ℕ) :
    WeakFrom (delta A 4) N ↔ 3 ≤ N := by
  constructor
  · intro hh
    by_contra hn
    exact (obstruction h).not_ge (hh 2 (by omega)).2
  · exact fun he n hn => (sharp h).weak n (he.trans hn)

/-- INTEGERS 25, A100, Conjecture 1. -/
theorem conjecture_one {A : ℕ → ℝ} (h : Source A) :
    ∃ N : ℕ, 0 < N ∧ WeakFrom (delta A 4) N :=
  ⟨3,by decide,(sharp h).weak⟩

end Zhao
