import Optimal

/-! A finite geometric budget can reach any prescribed interior node. -/

namespace Prony
open Finset

/-- The feasible dilations are nonempty even for an arbitrary center.
Take equally spaced nodes starting at the target, all with unit mass. -/
theorem reachable {n : ℕ} {L U t z : ℝ} {m : ℕ → ℝ}
    (hn : 0 < n) (hLU : z ∈ Set.Ioo L U) (ht : 0 < t) :
    ∃ e : ℝ, 0 ≤ e ∧ Hit n L U m (scaled e (fun k => t^k)) z := by
  let δ : ℝ := (U - z) / n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hδ : 0 < δ := div_pos (sub_pos.mpr hLU.2) hn'
  let x (i : Fin n) : ℝ := z + i.val * δ
  let p (k : ℕ) : ℝ := ∑ i : Fin n, 1 * x i ^ k
  have h : Rule L U p x (fun _ => 1) := by
    refine ⟨?_, ?_, ?_, fun _ => zero_lt_one, fun _ _ => rfl⟩
    · intro i j hij
      have hij' : (i.val : ℝ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
      exact add_lt_add_right (mul_lt_mul_of_pos_right hij' hδ) z
    · intro i
      exact hLU.1.trans_le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ.le))
    · intro i
      have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
      calc
        x i < z + n * δ := add_lt_add_right (mul_lt_mul_of_pos_right hi hδ) z
        _ = U := by rw [show (n : ℝ) * δ = U - z from mul_div_cancel₀ _ hn'.ne']; ring
  let d (k : ℕ) := |m k - p k| / t^k
  have hd (k : ℕ) (_ : k ∈ range (2*n)) : 0 ≤ d k :=
    div_nonneg (abs_nonneg _) (pow_nonneg ht.le _)
  refine ⟨∑ k ∈ range (2*n), d k, sum_nonneg hd, p, x, fun _ => 1, ⟨0, hn⟩, ?_, h, ?_⟩
  · intro k hk
    exact (div_le_iff₀ (pow_pos ht k)).mp (single_le_sum hd (mem_range.mpr hk))
  · simp [x]

end Prony
