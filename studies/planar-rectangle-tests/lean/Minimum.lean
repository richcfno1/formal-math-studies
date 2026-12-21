import Low

/-! Equality of the three weighted line profiles forces identical
rectangle multiplicities below forty edges. -/

namespace RectTest

set_option maxHeartbeats 1800000 in
theorem recover {L M : List (ℕ × ℕ)} (h : Lines L M) (hl : edges L < 40)
    (hm : edges M < 40) : L.Perm M := by
  have hl' : edges L < 64 := by omega
  have hm' : edges M < 64 := by omega
  have hf := far_perm h hl' hm'
  have r0 := low_eq hf _ (h.1 0)
  have r1 := low_eq hf _ (h.1 1)
  have r2 := low_eq hf _ (h.1 2)
  have r3 := low_eq hf _ (h.1 3)
  have r4 := low_eq hf _ (h.1 4)
  have c0 := low_eq hf _ (h.2.1 0)
  have c1 := low_eq hf _ (h.2.1 1)
  have c2 := low_eq hf _ (h.2.1 2)
  have c3 := low_eq hf _ (h.2.1 3)
  have c4 := low_eq hf _ (h.2.1 4)
  have dn4 := low_eq hf _ (h.2.2 (-4))
  have dn3 := low_eq hf _ (h.2.2 (-3))
  have dn2 := low_eq hf _ (h.2.2 (-2))
  have dn1 := low_eq hf _ (h.2.2 (-1))
  have d0 := low_eq hf _ (h.2.2 (0))
  have d1 := low_eq hf _ (h.2.2 (1))
  have d2 := low_eq hf _ (h.2.2 (2))
  have d3 := low_eq hf _ (h.2.2 (3))
  have d4 := low_eq hf _ (h.2.2 (4))
  have bl := (low_edges L).trans_lt hl
  have bm := (low_edges M).trans_lt hm
  norm_num [low, grid] at bl bm r0 r1 r2 r3 r4 c0 c1 c2 c3 c4 dn4 dn3 dn2 dn1 d0 d1 d2 d3 d4
  have e22 : L.count (2,2) = M.count (2,2) := by omega
  rw [List.perm_iff_count]
  rintro ⟨i,j⟩
  by_cases hij : 5 ≤ i+j
  · exact high h hl' hm' i j hij
  have hi : i ≤ 4 := by omega
  have hj : j ≤ 4 := by omega
  interval_cases i <;> interval_cases j <;> omega

end RectTest
