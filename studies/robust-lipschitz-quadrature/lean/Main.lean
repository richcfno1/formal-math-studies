import Sharpness

/-! Optimal rules, optimal designs, and the arithmetic of perturbations. -/
open Finset Filter
open scoped Topology
noncomputable section
namespace Robust
variable {n : ℕ} [NeZero n] {s e d : ℕ} {η : ℝ} {g : Data n}

theorem finite_iff (hg : Mesh g) (hη : 0 ≤ η) :
    (∃ A R, Guarantee g s e η A R) ↔ 2*s+e < n := by
  constructor
  · rintro ⟨A,R,h⟩
    exact lt_of_not_ge fun he => no_finite hg hη he h
  exact fun hd => ⟨_,_,recover_upper hg hd η⟩

theorem optimal_design (hη : 0 ≤ η) (hd : 2*s+e < n) :
    IsLeast {R | ∃ g : Data n, Mesh g ∧ ∃ A, Guarantee g s e η A R}
      (η + best n (2*s+e) / 4) := by
  refine ⟨⟨_,grid_mesh n,recover (grid n) s e η,?_⟩, ?_⟩
  · have h := recover_upper (grid_mesh n) hd η
    rw [radius, grid_exact hd] at h
    exact h
  rintro R ⟨g,hg,A,hA⟩
  have h := risk_lower hg hη hd hA
  unfold radius at h
  linarith only [h, best_le hg hd]

theorem optimal_layout (hg : Mesh g) (hη : 0 ≤ η) (hd : 2*s+e < n) :
    (∃ A, Guarantee g s e η A (η + best n (2*s+e) / 4)) ↔
      (g = grid n ∨ 2*s+e+1 = n) := by
  have he : (∃ A, Guarantee g s e η A (η + best n (2*s+e) / 4)) ↔
      worst g (2*s+e) = best n (2*s+e) := by
    constructor
    · rintro ⟨A,hA⟩
      have h := risk_lower hg hη hd hA
      unfold radius at h
      exact le_antisymm (by linarith only [h]) (best_le hg hd)
    intro hw
    have h := recover_upper hg hd η
    rw [radius, hw] at h
    exact ⟨_,h⟩
  rw [he]
  by_cases h : 2*s+e+1 = n
  · rw [saturated hg h, ← grid_exact hd, saturated (grid_mesh n) h]
    simp [h]
  rw [unique_grid hg (by omega), or_iff_left h]

theorem arithmetic_transition (hp : 0 < d) (hd : d < n) :
    (∃ A B : ℝ, ∀ g : Data n, Mesh g → ∀ i,
      -B*(worst g d - best n d) ≤ 2*d*(1/(n:ℝ))*dev g i ∧
      2*d*(1/(n:ℝ))*dev g i ≤ A*(worst g d - best n d)) ↔ (d+1).Coprime n := by
  constructor
  · rintro ⟨A,B,h⟩
    by_contra hbad
    let P : ℝ := 2*d*(1/(n:ℝ))
    have hP : 0 < P := by unfold P; have := npos n; positivity
    obtain ⟨g,hg,hg'⟩ := failure_of_linear hp hd hbad (A/P)
    have h₁ := mul_lt_mul_of_pos_left hg' hP
    rw [← mul_assoc, mul_div_cancel₀ _ hP.ne'] at h₁
    exact h₁.not_ge (h g hg 0).2
  intro hc
  obtain ⟨u,hu⟩ := inverse_exists hc
  exact ⟨u,(n:ℝ)-u,(optimal_coefficients hp hd hu _ _).mpr ⟨le_rfl,le_rfl⟩⟩

theorem sharp_energy (hp : 0 < d) (hd : d < n) (hr : ¬(d+1).Coprime n) :
    ∃ g : Data n, Mesh g ∧ 0 < energy (dev g) ∧
      (n:ℝ)*(worst g d - best n d) = ((n:ℝ)-d-1)*energy (dev g) := by
  obtain ⟨x,hx,hper,h0⟩ := resonant_direction hr
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',he⟩ := (ht.and ((quadratic_law hx hp hd hper).filter_mono
    nhdsWithin_le_nhds)).exists
  obtain ⟨hg,hl⟩ := he ht'.le
  refine ⟨_, hg, ?_, hl⟩
  have hh : dev (trial x t) 0 = t := by simp [dev, trial, h0]
  exact lt_of_lt_of_le (sq_pos_of_pos (show 0 < dev (trial x t) 0 by rwa [hh]))
    (single_le_sum (f := fun j => dev (trial x t) j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 0))

theorem five_sites :
    IsLeast {R | ∃ g : Data 5, Mesh g ∧ ∃ A, Guarantee g 1 0 0 A R} (11 / 100) ∧
    Undo 5 3 2 := by
  constructor
  · convert optimal_design (s := 1) (e := 0) (n := 5) (η := 0) le_rfl (by decide)
      using 1
    norm_num [best]
  · exact ⟨by decide, by decide⟩

theorem six_sites :
    ∃ g : Data 6, Mesh g ∧ 0 < energy (dev g) ∧
      6 * (worst g 2 - best 6 2) = 3 * energy (dev g) := by
  simpa only [Nat.cast_ofNat, show (6:ℝ)-2-1 = 3 by norm_num] using sharp_energy (d := 2) (n := 6) (by decide) (by decide) (by decide)

end Robust
