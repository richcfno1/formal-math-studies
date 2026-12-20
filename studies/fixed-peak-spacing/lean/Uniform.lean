import UniformSymmetry
import UniformRanks

namespace Peak
open scoped Classical
noncomputable section

theorem pattern_sum {n : ℕ} (hn : 0 < n) (p : List Bool)
    (x : Fin n → ℝ) (hx : Function.Injective x) (hu : ∀ i, x i < 1) :
    ∑ σ : Equiv.Perm (Fin n), indicator p 1 1 (List.ofFn (x ∘ σ)) = (count n p : ℝ) := by
  obtain ⟨π,g,hg,endpt,agree⟩ := rank_embedding hx hu
  let choice (τ : Equiv.Perm (Fin n)) : ℝ := if patternOf τ = p then 1 else 0
  calc
    _ = ∑ τ, choice τ := by
      apply Fintype.sum_equiv (Equiv.mulLeft π)
      intro σ
      exact indicator_ranked hn p (x ∘ σ) (hx.comp σ.injective) (fun i => hu (σ i))
        (π * σ) g hg endpt (fun i => agree (σ i))
    _ = _ := by
      unfold choice count
      exact Finset.sum_boole (R := ℝ) _ _

/-- Exact bridge between discrete peak counts and the iterated integral.
The hypothesis excludes length zero, where the two sentinels would be adjacent. -/
theorem uniform (n : ℕ) (hn : 0 < n) (p : List Bool) :
    (count n p : ℝ) = (n.factorial : ℝ) * vol n (indicator p 1 1) := by
  have h := indicator_integrable (n := n) p 1 1
  rw [vol_eq_cube _ h]
  exact sum_by_symmetry h (pattern_sum hn p)

end
end Peak
