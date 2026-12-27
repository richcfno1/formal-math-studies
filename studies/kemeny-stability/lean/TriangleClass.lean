import Rigidity
import BypassTight
import Triangle

/-! Equality on three vertices. Without loops, if both orientations have
positive weight then the odds bound is their weighted average. -/

namespace Kemeny

open Finset

variable {P : Fin 3 → Fin 3 → ℝ}

/-- There are two directed tours. The other six loopless maps contribute
one term each to the sum of their probability-weighted odds. -/
theorem triangle_totals (hp : Law P) (hl : ∀ i, P i i = 0)
    (hf : forward ∈ supported P) (hb : backward ∈ supported P) :
    oneMass P = 2 + (wt P forward + wt P backward) ∧
    twoMass P = 6 ∧
    wt P forward * odds P forward + wt P backward * odds P backward =
      1 - (wt P forward + wt P backward) := by
  have h0 : P 0 2 = 1 - P 0 1 := by
    have he := hp.2 0
    rw [Fin.sum_univ_three, hl] at he
    linarith
  have h1 : P 1 0 = 1 - P 1 2 := by
    have he := hp.2 1
    rw [Fin.sum_univ_three, hl] at he
    linarith
  have h2 : P 2 1 = 1 - P 2 0 := by
    have he := hp.2 2
    rw [Fin.sum_univ_three, hl] at he
    linarith
  rw [one_mass_coeff hp, two_mass_coeff hp, forest_one, forest_two]
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_three, Matrix.det_fin_three, cut, Matrix.one_apply,
      wt, Fin.prod_univ_three, forward, backward, hl, h0, h1, h2]
    ring
  · norm_num [Fin.sum_univ_three, Matrix.det_fin_three, cut, Matrix.one_apply, hl]
  · have h01 : 0 < P 0 1 := step_pos hp hf 0
    have h12 : 0 < P 1 2 := step_pos hp hf 1
    have h20 : 0 < P 2 0 := step_pos hp hf 2
    have h02 : 0 < P 0 2 := step_pos hp hb 0
    have h10 : 0 < P 1 0 := step_pos hp hb 1
    have h21 : 0 < P 2 1 := step_pos hp hb 2
    norm_num [odds, Fin.sum_univ_three, wt, Fin.prod_univ_three, forward, backward]
    field_simp
    rw [h0, h1, h2]
    ring

theorem triangle_balanced (hp : Law P) (hd : 0 < oneMass P) (hl : ∀ i, P i i = 0)
    (hf : forward ∈ supported P) (hb : backward ∈ supported P)
    (he : odds P forward = odds P backward) : Tight P := by
  obtain ⟨ha, hm, ho⟩ := triangle_totals hp hl hf hb
  let s := wt P forward + wt P backward
  have hs : 0 < s := add_pos (mem_supported.mp hf).2 (mem_supported.mp hb).2
  have hd' : 0 < 2 + s := ha ▸ hd
  rw [← he, ← add_mul] at ho
  have ho' : odds P forward = (1 - s) / s := by
    rw [eq_div_iff hs.ne', mul_comm]
    exact ho
  have hx : excess P = 6 / (2 + s) - 2 := by norm_num [excess, ha, hm, s]
  intro f h
  have hsame : odds P f = odds P forward := by
    rcases tour_three (mem_supported.mp h).1 with rfl | rfl
    · rfl
    · exact he.symm
  apply le_of_eq
  rw [hsame, ho', hx, price]
  norm_num
  field_simp
  ring

/-- Every tour in a tight law attains the same odds value. -/
theorem triangle_equal (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1)
    (ht : Tight P) (hf : forward ∈ supported P) (hb : backward ∈ supported P) :
    odds P forward = odds P backward := by
  have h (f : Fin 3 → Fin 3) (hmem : f ∈ supported P) :
      odds P f * price (Fintype.card (Fin 3)) (excess P) =
        Fintype.card (Fin 3) * excess P := by
    apply mul_left_cancel₀ (mem_supported.mp hmem).2.ne'
    rw [tight_bill hp hd hx ht hmem]
    exact (sum_eq_sum_iff_of_le (fun _ h => tight_lower hp hd ht h)).mp
      (tight_balance hp hd hx ht).symm _ hmem |>.symm
  have hg : 0 < price (Fintype.card (Fin 3)) (excess P) := by
    rw [price]
    exact mul_pos (by norm_num) (sub_pos.mpr hx)
  exact mul_right_cancel₀ hg.ne' ((h _ hf).trans (h _ hb).symm)

theorem triangle_iff (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1)
    (hx0 : 0 < excess P) :
    Tight P ↔ (∃ f ∈ supported P, ∃ i, P = bypass f i (1 - P i (f i))) ∨
      ((∀ i, P i i = 0) ∧ forward ∈ supported P ∧ backward ∈ supported P ∧
       odds P forward = odds P backward) := by
  constructor
  · intro ht
    obtain ⟨f, hf⟩ := supported_nonempty hp hd hx
    by_cases hu : ∀ g ∈ supported P, g = f
    · exact Or.inl ⟨f, hf, tight_form_unique hp hd hx hx0 ht (by decide) hf hu⟩
    push Not at hu
    obtain ⟨g,hg,hne⟩ := hu
    have hboth : forward ∈ supported P ∧ backward ∈ supported P := by
      rcases tour_three (mem_supported.mp hf).1 with rfl | rfl <;>
        rcases tour_three (mem_supported.mp hg).1 with rfl | rfl <;> simp_all
    obtain ⟨hF,hB⟩ := hboth
    refine Or.inr ⟨?_, hF, hB, triangle_equal hp hd hx ht hF hB⟩
    intro i
    apply le_antisymm _ (hp.1 _ _)
    apply le_of_not_gt
    intro hi
    exact (show ∀ j, ¬(j = forward j ∨ j = forward (forward j)) by decide) i
      (tight_steps hp hd hx hx0 ht hF i i hi)
  · rintro (⟨f,hf,i,he⟩ | ⟨hl,hf,hb,he⟩)
    · rw [he]
      exact bypass_tight (mem_supported.mp hf).1 i (by decide)
        (sub_nonneg.mpr (entry_le hp _ _)) (sub_lt_self _ (step_pos hp hf i))
    · exact triangle_balanced hp hd hl hf hb he

end Kemeny
