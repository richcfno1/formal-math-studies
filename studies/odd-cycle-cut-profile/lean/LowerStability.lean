import Majority
import Holes

/-!
# Stability at the lower endpoint

The comparison is on the original weighted vertex space. One error
measures missing edge capacity. The other is the mass discrepancy
between the classes and their extremal template.
-/

namespace OddCut

open Finset
noncomputable section

variable {V : Type} [Fintype V] {w : V → ℝ} {A : V → V → ℝ} {d : ℝ} {a : V → I}

def bottom (d : ℝ) (i j : I) : ℝ :=
  if j = i ∨ j = nx i then low d else high d

def discrepancy (m r : I → ℝ) : ℝ := ∑ i, |m i - r i|

theorem discrepancy_pos (m r : I → ℝ) : 0 ≤ discrepancy m r :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem discrepancy_zero {m r : I → ℝ} (he : discrepancy m r = 0) : m = r := by
  funext i
  exact sub_eq_zero.mp (abs_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (m j-r j))).mp he i (mem_univ i)))

theorem bottom_positions : ∀ i, pv i ≠ i ∧ pv i ≠ nx i ∧
    nx (nx i) ≠ i ∧ nx (nx i) ≠ nx i ∧ pv (pv i) ≠ i ∧ pv (pv i) ≠ nx i := by decide

theorem bottom_diff (h : RingModel w A a d) (i : I) :
    discrepancy (size w a) (bottom d i) =
      2 * (size w a i + size w a (nx i) - 2*low d) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := bottom_positions i
  have ht := size_total h.prob a
  rw [around _ i] at ht
  rw [discrepancy, around _ i]
  simp only [bottom, h1,h2,h3,h4,h5,h6, or_self, ite_false, true_or, or_true, ite_true]
  rw [abs_of_nonneg (sub_nonneg.mpr (mass_large h _)),
      abs_of_nonneg (sub_nonneg.mpr (mass_large h _)),
      abs_of_nonpos (sub_nonpos.mpr (mass_small h _)),
      abs_of_nonpos (sub_nonpos.mpr (mass_small h _)),
      abs_of_nonpos (sub_nonpos.mpr (mass_small h _))]
  unfold low high
  linarith

/-- Every cut, including a nonoptimal cut, gives a quantitative certificate. -/
theorem lower_stability (h : RingModel w A a d) (hd : 0 < low d) (b : V → Bool) :
    ∃ i, low d * discrepancy (size w a) (bottom d i) ≤ 8*(loss w A b - low d^2) ∧
      low d * missing w A a ≤ 4*high d*(loss w A b - low d^2) := by
  obtain ⟨i,h1,h2⟩ := adjacent_witness h hd.le b
  have hm : low d * (size w a i + size w a (nx i) - 2*low d) ≤
      4*(loss w A b - low d^2) := by linarith
  have hu := hd.le.trans ((mass_large h i).trans (mass_small h i))
  refine ⟨i, ?_, ?_⟩
  · rw [bottom_diff h]
    linarith
  · linarith [mul_le_mul_of_nonneg_left hm hu,
      mul_le_mul_of_nonneg_left (holes_by_pair h i) hd.le]

/-- Exact lower rigidity for an arbitrary incomplete pentagonal support. -/
theorem model_min_iff (h : RingModel w A a d) (hd : 0 < low d) :
    (∃ b, loss w A b = low d^2) ↔ A = full a ∧ ∃ i, size w a = bottom d i := by
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨i,h1,h2⟩ := lower_stability h hd b
    rw [hb,sub_self,mul_zero] at h1 h2
    refine ⟨(no_holes h).mp ?_, i, discrepancy_zero ?_⟩
    · exact le_antisymm (le_of_mul_le_mul_left (by simpa using h2 :
        low d * missing w A a ≤ low d * 0) hd) (missing_pos h)
    · exact le_antisymm (le_of_mul_le_mul_left (by simpa using h1 :
        low d * discrepancy (size w a) (bottom d i) ≤ low d * 0) hd) (discrepancy_pos _ _)
  · rintro ⟨he,i,hi⟩
    have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ => hole_pos h j)).mp
      ((no_holes h).mpr he) i (mem_univ i)
    refine ⟨_, (seam_loss h i).trans ?_⟩
    rw [← sub_eq_zero.mp hz, hi]
    simp [bottom, sq]

end
end OddCut
