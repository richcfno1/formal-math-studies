import Means

namespace BlockBound
open Finset
noncomputable section

variable {Ω I : Type} [Fintype Ω] [Fintype I] [DecidableEq I]

theorem total_count (S : Ω → Finset I) :
    ∑ s, count S s = Fintype.card Ω := by
  have e (s) : count S s = ∑ x : Ω, if S x = s then 1 else 0 := by
    simp [count]
  simp_rw [e]
  rw [sum_comm]
  simp

omit [Fintype I] in
theorem support_count_pos (S : Ω → Finset I) (x : Ω) : 0 < count S (S x) :=
  card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

theorem cell_sq {R a L b : ℝ} (ha : a ≤ R) (cap : a ≤ b) (pos : 0 ≤ R)
    (le : R ≤ L) : R ^ 2 ≤ (L + b) * R - L * a := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_right cap pos]

end
end BlockBound
