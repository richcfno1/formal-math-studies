import FiveAtoms

/-! A pentagon with four equal masses and two attenuated joins. -/

namespace OddCut

open Finset
noncomputable section

def heavy (q : ℝ) : I → ℝ := ![1-4*q,q,q,q,q]

def lightEdges (p : ℝ) (i j : I) : ℝ :=
  if Near i j then (if i = 0 ∨ j = 0 then p else 1) else 0

variable {p d q r : ℝ}

theorem heavy_model (hq : 0 < q) (hu : 5*q ≤ 1) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (he : q ≤ (1-4*q)*p) :
    RingModel (heavy q) (lightEdges p) id (2*q*p) := by
  constructor
  · constructor
    · intro i
      fin_cases i <;> norm_num [heavy] <;> linarith
    · rw [five_sum]
      norm_num [heavy]
      ring
  · constructor
    · intro i j
      unfold lightEdges
      exact if_congr (near_rev i j) (if_congr or_comm rfl rfl) rfl
    · intro i j
      unfold lightEdges
      split_ifs <;> first | assumption | norm_num
    · intro i j
      unfold lightEdges
      split_ifs <;> first | assumption | norm_num
  · intro i
    have hle := mul_le_of_le_one_right hq.le hp1
    rw [avg,five_sum]
    fin_cases i <;> norm_num [heavy,lightEdges,Near,nx,pv] <;> linarith
  · exact Function.surjective_id
  · intro i j hij
    by_contra h
    simp [lightEdges, show ¬Near i j from h] at hij

theorem heavy_fixed (hq : 0 < q) (hu : 5*q ≤ 1) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (he : q ≤ (1-4*q)*p) :
    Fixed (heavy q) (lightEdges p) (2*q*p) (q^2) := by
  have h := heavy_model hq hu hp hp1 he
  have hl : q^2 ≤ distance (heavy q) (lightEdges p) := by
    apply atom_bound h
    intro i
    have hm := mul_le_mul_of_nonneg_left he hq.le
    fin_cases i <;> norm_num [heavy,lightEdges,Near,nx,pv] <;> linarith
  refine ⟨dense_of_model h ((sq_pos_of_pos hq).trans_le hl),le_antisymm ?_ hl,0,?_⟩
  · have hu' := join_cap h 1
    rw [atom_sizes] at hu'
    simpa [heavy,nx,sq] using hu'
  · rw [avg,five_sum]
    norm_num [heavy,lightEdges,Near,nx,pv]
    ring

theorem weighted_five (ht : 3 < 8*d) (hr : Region d r) (hf : fits d r) :
    ∃ (w : I → ℝ) (A : I → I → ℝ), Fixed w A d r := by
  by_cases h : r ≤ cap d
  · obtain ⟨w,hw⟩ := five_realize ht hr.1 hr.2.1 h
    exact ⟨w,_,hw⟩
  have hd : 0 < d := by linarith
  have hp : 0 < r := (sq_pos_of_pos (show 0 < 3*d-1 by linarith)).trans_le hr.2.1
  have hq := Real.sqrt_pos_of_pos hp
  have hs := Real.sq_sqrt hp.le
  have hu : 5*Real.sqrt r ≤ 1 := by nlinarith [hr.2.2.1]
  have hhalf : d ≤ 2*Real.sqrt r := by
    have hd' := hr.1
    have hc : d^2 ≤ 4*cap d := by unfold cap; nlinarith
    nlinarith
  let p := d/(2*Real.sqrt r)
  have hp0 : 0 ≤ p := div_nonneg hd.le (by linarith)
  have hp1 : p ≤ 1 := (div_le_iff₀ (by linarith : 0 < 2*Real.sqrt r)).mpr (by linarith)
  have he : Real.sqrt r ≤ (1-4*Real.sqrt r)*p := by
    unfold fits at hf
    unfold p
    rw [← mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith
  have hh := heavy_fixed hq hu hp0 hp1 he
  rw [show 2*Real.sqrt r*p = d from mul_div_cancel₀ _ (by linarith),hs] at hh
  exact ⟨_,_,hh⟩

end
end OddCut
