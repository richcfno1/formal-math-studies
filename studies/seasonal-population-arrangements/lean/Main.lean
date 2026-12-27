import Dynamics
import Expansion

/-!
# Stability of cyclic arrangements in a seasonal Beverton–Holt equation

The comparison theorem applies to all cyclic smoothings and all pairs
of positive carrying capacities. At weak contrast, a separate uniform
bound yields the unique arithmetic optimum for every pulse count.
-/

namespace Season
open Finset
noncomputable section

variable {m : ℕ} [NeZero m] {n k a b s : ℕ} {i j : ZMod m}
  {g h : ZMod m → ℕ} {r A t : ℝ}

open Filter Topology

def resolution (r : ℝ) (n : ℕ) : ℝ := 4*curve r n / ((1-r^n)*(1-r^2))

theorem defect_two (hv : ¬ (b=a ∨ b=a+1)) : 2≤excess b a := by
  unfold excess
  rcases lt_or_ge b a with hb|hb
  · have hl : (b:ℝ)+1 ≤ a := by exact_mod_cast Nat.succ_le_iff.mpr hb
    nlinarith [sq_nonneg ((b:ℝ)-a+1)]
  · have hl : (a:ℝ)+2 ≤ b := by exact_mod_cast (show a+2≤b by omega)
    nlinarith [sq_nonneg ((b:ℝ)-a-2)]

theorem defect_floor (hg : Timing g n) (hn : ¬ Rotation g (mechanical m n)) :
    2 ≤ uneven g n := by
  have hd : ¬Evenly g n := fun hh => hn (balanced_rotation hg hh)
  unfold Evenly at hd
  push Not at hd
  obtain ⟨i,k,hk,ht,hu⟩ := hd
  have he : 2 ≤ excess (lag g i k) (k*n/m) := defect_two (by tauto)
  have h₀ (j : ℕ) (l : ZMod m) (_ : l ∈ univ) : 0 ≤ excess (lag g l j) (j*n/m) :=
    excess_nonneg _ _
  have h₁ := he.trans (single_le_sum (h₀ k) (mem_univ i))
  exact h₁.trans (single_le_sum (fun j _ => sum_nonneg (h₀ j)) (mem_range.mpr hk))

theorem separation (hr : Rate r) (hg : Timing g n) (hn : ¬ Rotation g (mechanical m n)) :
    resolution r n ≤ moment r g-moment r (mechanical m n) := by
  have hh := mechanical_timing (timed_pos hg)
  rw [resolution,div_le_iff₀ (mul_pos (denominator hr hg) (square_rate hr)),
    mul_comm (_-_ : ℝ),mul_assoc (1-r^n),moment_delta hr hh hg]
  have h₀ := mul_le_mul_of_nonneg_left (defect_floor hg hn) (curve_pos hr n).le
  linarith [even_stability hr hg hh (mechanical_even m n)]

theorem mean_min_stability (ha : Level r A) (hg : Timing g n)
    (hn : ¬ Rotation g (mechanical m n)) :
    resolution r n-budget r A m ≤ A^3 * (n*(mean r A g-mean r A (mechanical m n))) :=
  (sub_le_sub (separation ha.1 hg hn) (le_refl (budget r A m))).trans
    (mean_expansion ha (mechanical_timing (timed_pos hg)) hg).1

theorem mean_minimum (ha : Level r A) (hg : Timing g n)
    (hw : budget r A m < resolution r n) :
    mean r A (mechanical m n) ≤ mean r A g ∧
    (mean r A (mechanical m n) = mean r A g ↔ Rotation g (mechanical m n)) := by
  by_cases hz : Rotation g (mechanical m n)
  · have he := (mean_rigid ha hg (mechanical_timing (timed_pos hg)) (rotation_smooth hz)).mpr hz
    exact ⟨he.ge,iff_of_true he.symm hz⟩
  · have ht := (sub_pos.mpr hw).trans_le (mean_min_stability ha hg hz)
    have hh := pos_of_mul_pos_right ht (pow_pos (base_pos ha) 3).le
    have he := sub_pos.mp (pos_of_mul_pos_right hh (Nat.cast_nonneg _))
    exact ⟨he.le,iff_of_false he.ne hz⟩

theorem weak_regime (hr : Rate r) (hm : m≤n) :
    ∀ᶠ A in atTop, Level r A ∧ budget r A m < resolution r n := by
  have hg := mechanical_timing hm
  have hp : 0<resolution r n := div_pos (mul_pos (by norm_num) (curve_pos hr n))
    (mul_pos (denominator hr hg) (square_rate hr))
  exact ((eventually_gt_atTop _).and ((budget_limit m r).eventually (gt_mem_nhds hp))).mono
    fun A h => ⟨⟨hr,h.1⟩,h.2⟩

theorem strict_pair (hr : Rate r) (hm : 2≤m) (hb : 2≤b) :
    ∃ g h : ZMod m → ℕ, Timing g (m*b) ∧ Timing h (m*b) ∧ Smoother g h ∧
      ¬ Rotation g h ∧ moment r g < moment r h ∧
        ∀ A, Level r A → mean r A g < mean r A h := by
  let g := constant m b
  let h := spike m 1 (m*(b-1))
  have hg : Timing g (m*b) := constant_timing m (by omega)
  have hh : Timing h (m*b) := by
    have he := spike_timing m (m*(b-1)) (le_refl 1)
    rw [← Nat.mul_add,show 1+(b-1)=b by omega] at he
    exact he
  have hs : Smoother g h := constant_smoother hh
  have hd : ¬ Rotation g h := by
    intro he
    obtain ⟨j,hj⟩ := rotation_symm he
    have hu := hj 1
    have : Fact (1<m) := ⟨hm⟩
    have hv : (1:ZMod m) ≠ 0 := one_ne_zero
    simp [g,h,spike,constant,hv] at hu
    omega
  exact ⟨g,h,hg,hh,hs,hd,lt_of_le_of_ne (moment_order hr hg hh hs)
    (fun he => hd ((moment_rigid hr hg hh hs).mp he)),fun _ ha =>
      lt_of_le_of_ne (mean_order ha hg hh hs) (fun he => hd ((mean_rigid ha hg hh hs).mp he))⟩


end
end Season
