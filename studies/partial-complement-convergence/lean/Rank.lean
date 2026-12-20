import Dual

noncomputable section
namespace Dispersion
open Finset


open Filter
open scoped Topology

variable {θ : ℝ}

theorem down_bounds (h : 0 < θ) (x : ℕ) :
    (down θ x:ℝ) ≤ (x+1)*θ ∧ (x+1)*θ < (down θ x:ℝ)+1 :=
  (Nat.floor_eq_iff (by positivity)).mp rfl

theorem up_bounds (h : 0 < θ) (x : ℕ) :
    (up θ x:ℝ) < (x+1)*θ ∧ (x+1)*θ ≤ (up θ x:ℝ)+1 := by
  have a : 0 < ((x:ℝ)+1)*θ := by positivity
  have b := Nat.ceil_pos.mpr a
  have z : up θ x+1 = ⌈((x:ℝ)+1)*θ⌉₊ := Nat.sub_add_cancel b
  have t := (Nat.ceil_eq_iff (Nat.succ_ne_zero (up θ x))).mp z.symm
  simpa using t

theorem opposite (h : 0 < θ) : Dual (down θ) (up θ⁻¹) := by
  constructor
  · intro x y
    have a := down_bounds h x
    have b := up_bounds (inv_pos.mpr h) y
    have r : ((up θ⁻¹ y:ℝ))*θ < y+1 ∧ (y:ℝ)+1 ≤ ((up θ⁻¹ y:ℝ)+1)*θ := by
      rw [← lt_div_iff₀ h,← div_le_iff₀ h,div_eq_mul_inv]
      exact b
    constructor
    · intro v
      have u : (y:ℝ)+1 ≤ (down θ x:ℝ) := by exact_mod_cast v
      by_contra! e
      have w : (x:ℝ)+1 ≤ (up θ⁻¹ y:ℝ) := by exact_mod_cast e
      nlinarith
    intro v
    have u : (up θ⁻¹ y:ℝ) ≤ (x:ℝ) := by exact_mod_cast v
    by_contra! e
    have w : (down θ x:ℝ) ≤ y := by exact_mod_cast e
    nlinarith
  intro x y
  have a := (down_bounds h x).1
  have b := (up_bounds (inv_pos.mpr h) y).1
  have w : (down θ x:ℝ)*(up θ⁻¹ y:ℝ) < ((x:ℝ)+1)*((y:ℝ)+1) := by
    calc
      _ ≤ ((x:ℝ)+1)*θ*(up θ⁻¹ y:ℝ) := mul_le_mul_of_nonneg_right a (by positivity)
      _ < ((x:ℝ)+1)*θ*((y+1)*θ⁻¹) := mul_lt_mul_of_pos_left b (by positivity)
      _ = _ := by field_simp
  exact_mod_cast w

theorem opposite_left (h : 0 < θ) : Dual (up θ) (down θ⁻¹) := by
  simpa only [inv_inv] using (opposite (inv_pos.mpr h)).flip

theorem rank_R (h : 0 < θ) : R (rank θ) := (opposite h).regular

theorem leftRank_R (h : 0 < θ) : R (leftRank θ) := (opposite_left h).regular

theorem rank_T (h : 0 < θ) : T (rank θ) = leftRank θ⁻¹ := (opposite h).transpose

theorem leftRank_T (h : 0 < θ) : T (leftRank θ) = rank θ⁻¹ := (opposite_left h).transpose

theorem left_gap (h : 0 < θ) (i : ℕ) : ∀ᶠ z in 𝓝[<] θ, down z i = up θ i := by
  obtain ⟨a,b⟩ := up_bounds h i
  rw [mul_comm,← div_lt_iff₀ (by positivity)] at a
  have p : ∀ᶠ z in 𝓝[<] θ, z < θ := self_mem_nhdsWithin
  filter_upwards [p,(eventually_gt_nhds a).filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds] with z t u w
  apply (Nat.floor_eq_iff (by positivity : 0 ≤ ((i:ℝ)+1)*z)).mpr
  rw [div_lt_iff₀ (by positivity),mul_comm z] at u
  exact ⟨u.le,(mul_lt_mul_of_pos_left t (by positivity)).trans_le b⟩

theorem left_limit (h : 0 < θ) : Tendsto rank (𝓝[<] θ) (𝓝 (leftRank θ)) := by
  apply tendsto_pi_nhds.mpr
  intro n
  apply tendsto_nhds_of_eventually_eq
  have w : ∀ᶠ z in 𝓝[<] θ, ∀ i ∈ range n, down z i = up θ i :=
    (Finset.eventually_all _).mpr (fun i _ => left_gap h i)
  exact w.mono (fun _ a => congrArg (fun k => n+1+k) (sum_congr rfl a))

end Dispersion
