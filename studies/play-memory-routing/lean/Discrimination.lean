import Faces

noncomputable section
namespace Memory
variable {ι : Type*}

namespace Grid

open Clock
namespace Setup
variable (D : Setup ι) {w : List ℝ}

variable [Fintype ι]

def response (g : ι → ℝ) (w : List ℝ) := ∑ i, g i * D.R.run D.p w i

def contrast (g h : ι → ℝ) (c : ℝ) (w : List ℝ) :=
  |D.response g w - D.response h w| - c * travel D.x w

theorem dual_score (g h : ι → ℝ) (c : ℝ) (w : List ℝ) :
    D.contrast g h c w = max (D.score (g-h) c w) (D.score (h-g) c w) := by
  have he (a b : ι → ℝ) : D.score (a-b) c w =
      D.response a w - D.response b w - c * travel D.x w := by
    simp only [score,response,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [contrast,he,he,abs_eq_max_neg,neg_sub,max_sub_sub_right]

theorem discriminate (g h : ι → ℝ) (c : ℝ) (hw : D.ok w) :
    ∃ v ∈ D.candidates, ∀ u, D.ok u → D.contrast g h c u ≤ D.contrast g h c v := by
  obtain ⟨v,hv,h₁⟩ := D.maximum (g-h) c hw
  obtain ⟨z,hz,h₂⟩ := D.maximum (h-g) c hw
  have hu (u) (he : D.ok u) :
      D.contrast g h c u ≤ max (D.contrast g h c v) (D.contrast g h c z) := by
    rw [D.dual_score,D.dual_score,D.dual_score]
    exact max_le_max ((h₁ u he).trans (le_max_left ..)) ((h₂ u he).trans (le_max_right ..))
  rcases le_total (D.contrast g h c v) (D.contrast g h c z) with l|l
  · exact ⟨z,hz,fun u he => (hu u he).trans_eq (max_eq_right l)⟩
  exact ⟨v,hv,fun u he => (hu u he).trans_eq (max_eq_left l)⟩

theorem same_outputs (g h : ι → ℝ) :
    (∀ v, D.ok v → D.response g v = D.response h v) ↔
      ∀ v ∈ D.candidates, D.response g v = D.response h v := by
  refine ⟨fun a v hv => a v (D.valid hv),?_⟩
  intro a v hv
  obtain ⟨z,hz,hm⟩ := D.discriminate g h 0 hv
  have he := hm v hv
  simp only [contrast,a z hz,sub_self,abs_zero,zero_mul,sub_zero] at he
  exact sub_eq_zero.mp (abs_nonpos_iff.mp he)

omit [Fintype ι] in
theorem end_grid (hw : w ∈ D.candidates) (i : ι) : whole (D.R.run D.p w i) := by
  have he : w.map (snap 1) = w := List.map_congr_left
    (g := id) (fun z hz => fixed one_pos (D.integral_word hw _ hz)) |>.trans (List.map_id _)
  have h := run D.R D.hr one_pos D.p D.hp w i
  rw [he] at h
  exact h.symm ▸ integral 1 (D.R.run D.p w i)

end Setup
end Grid
end Memory
