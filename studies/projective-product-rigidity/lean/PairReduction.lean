import Local

/-!
# Reducing a mixture to two intermediate states

One linear constraint fixes a ratio of two output entries. A second
functional measures whether the other ratio improves. Both are preserved
in the required directions by a mixture of at most two points.
-/
namespace Projective
open Finset Matrix
variable {J : Type} [Fintype J]

def Gate (d : J → ℝ) : Prop := (∀ i, 0 ≤ d i) ∧ ∃ i, 0 < d i

/-- A two-point form of the supporting-line argument. -/
theorem two_atoms {d f g : J → ℝ} (hd : Gate d)
    (hf : ∑ i, d i*f i = 0) (hg : ∑ i, d i*g i = 0) :
    ∃ i j s t, 0 < s ∧ 0 < t ∧ s*f i+t*f j = 0 ∧ 0 ≤ s*g i+t*g j := by
  classical
  by_contra! h
  have hz (i : J) (hi : f i = 0) : g i < 0 := by
    have e := h i i 1 1 one_pos one_pos (by rw [hi]; ring)
    linarith
  let S := univ.filter fun i => 0 < d i ∧ 0 < f i
  by_cases hS : S.Nonempty
  · obtain ⟨m,hm,hmax⟩ := exists_max_image S (fun i => g i/f i) hS
    obtain ⟨_,hdm,hfm⟩ := mem_filter.mp hm
    have lt (i : J) (hi : f i < 0) : f m*g i < g m*f i := by
      have e := h m i (-f i) (f m) (by linarith) hfm (by ring)
      linarith
    have he : ∃ j, 0 < d j ∧ f j < 0 := by
      by_contra! hh
      have hp (i : J) (_ : i ∈ univ) : 0 ≤ d i*f i := by
        rcases (hd.1 i).eq_or_lt with he|he
        · rw [← he,zero_mul]
        · exact mul_nonneg he.le (hh i he)
      exact (mul_pos hdm hfm).ne' ((sum_eq_zero_iff_of_nonneg hp).mp hf m (mem_univ m))
    obtain ⟨j,hj,hfj⟩ := he
    have hn : ∑ i, d i*(f m*g i) < ∑ i, d i*(g m*f i) := by
      refine sum_lt_sum ?_ ⟨j,mem_univ _,mul_lt_mul_of_pos_left (lt j hfj) hj⟩
      intro i _
      rcases (hd.1 i).eq_or_lt with e|e
      · rw [← e,zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ e.le
      rcases lt_trichotomy (f i) 0 with hi|hi|hi
      · exact (lt i hi).le
      · rw [hi,mul_zero]
        exact (mul_neg_of_pos_of_neg hfm (hz i hi)).le
      rw [mul_comm (f m)]
      exact (div_le_div_iff₀ hi hfm).mp (hmax i (mem_filter.mpr ⟨mem_univ i,e,hi⟩))
    simp only [mul_left_comm _ (f m),mul_left_comm _ (g m),← mul_sum,hg,hf,mul_zero] at hn
    exact lt_irrefl _ hn
  · have hle (i : J) (_ : i ∈ univ) : d i*f i ≤ 0 := by
      rcases (hd.1 i).eq_or_lt with e|e
      · rw [← e,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos e.le (le_of_not_gt fun hpos =>
        hS ⟨i,mem_filter.mpr ⟨mem_univ _,e,hpos⟩⟩)
    have hg' (i : J) (hi : 0 < d i) : d i*g i < 0 := by
      have e := (sum_eq_zero_iff_of_nonpos hle).mp hf i (mem_univ i)
      exact mul_neg_of_pos_of_neg hi (hz i ((mul_eq_zero.mp e).resolve_left hi.ne'))
    obtain ⟨i,hi⟩ := hd.2
    have hgn (j : J) (_ : j ∈ univ) : d j*g j ≤ 0 := by
      rcases (hd.1 j).eq_or_lt with e|e
      · rw [← e,zero_mul]
      · exact (hg' j e).le
    exact (hg' i hi).ne ((sum_eq_zero_iff_of_nonpos hgn).mp hg i (mem_univ i))

end Projective
