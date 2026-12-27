import Margin

noncomputable section
namespace Fusion
variable {ι : Type*}
variable (M : Mass ι) (G : Graph ι) (i j k : ι)

open Classical in
def stairs (d : ℝ) : ι → ℝ :=
  fun a => if a = i then d else if a = j then 0
    else if below M G i j a ≤ above M G i j a then -1 else d+1

theorem stair_ends (hne : i ≠ j) (d : ℝ) :
    stairs M G i j d i = d ∧ stairs M G i j d j = 0 := by
  simp [stairs,hne.symm]

theorem inner_eq (hne : i ≠ j) {d : ℝ} (hd : 0 < d) (hi : k ≠ i) (hj : k ≠ j)
    {q : Flow ι} (h : G.tight q (stairs M G i j d)) :
    term M G i j k = contribution M q i j k := by
  obtain ⟨ha,hb⟩ := stair_ends M G i j hne d
  by_cases h' : below M G i j k ≤ above M G i j k
  · have low : stairs M G i j d k = -1 := by simp [stairs,hi,hj,h']
    have a := h.2 i k (by rw [ha,low]; linarith)
    have b := h.2 j k (by rw [hb,low]; linarith)
    simp only [term,hi,hj,↓reduceIte,min_eq_left h']
    simp [below,a,b,contribution]
  have high : stairs M G i j d k = d+1 := by simp [stairs,hi,hj,h']
  have a := h.2 k i (by rw [ha,high]; linarith)
  have b := h.2 k j (by rw [hb,high]; linarith)
  simp only [term,hi,hj,↓reduceIte,min_eq_right (le_of_not_ge h')]
  simp only [above,contribution,a.1,a.2,b.1,b.2]
  ring

variable [Fintype ι]

theorem sharp_margin (hne : i ≠ j) {d : ℝ} (hd : 0 < d)
    {q : Flow ι} (h : G.tight q (stairs M G i j d)) :
    margin M G i j = divg q i / M.m i - divg q j / M.m j := by
  rw [← contribution_sum]
  obtain ⟨ha,hb⟩ := stair_ends M G i j hne d
  have hij : stairs M G i j d j < stairs M G i j d i := by rwa [ha,hb]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hi : a = i
  · subst a
    exact term_eq_left M G i j h hij
  by_cases hj : a = j
  · subst a
    exact term_eq_right M G i j h hij
  exact inner_eq M G i j a hne hd hi hj h

end Fusion
