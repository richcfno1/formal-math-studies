import Saturation

/-!
# The exact local polynomial

Near the grid, no mask other than a complete consecutive block can be
worst. Along a fixed ray compare the linear terms first, then the quadratic
terms on the tied face. The resulting expression is exact for small t.
-/
open Finset Filter
open scoped Topology
noncomputable section
namespace Robust
variable {n : ℕ} [NeZero n] {d : ℕ} {x : Data n}

def trial (x : Data n) (t : ℝ) (i : ZMod n) := 1/n + t * x i

def slope (x : Data n) (d : ℕ) (i : ZMod n) := 2*d*(1/(n:ℝ))*window x i (d+1)

def Leads (x : Data n) (d : ℕ) (i : ZMod n) : Prop :=
  (∀ j, slope x d j ≤ slope x d i) ∧
    ∀ j, slope x d j = slope x d i → residual x j d ≤ residual x i d

theorem pick_leader (x : Data n) (d : ℕ) : ∃ i, Leads x d i := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (slope x d) univ_nonempty
  let U := univ.filter fun j => slope x d j = slope x d i
  obtain ⟨k,hk,hm⟩ := U.exists_max_image (fun j => residual x j d) ⟨i,by simp [U]⟩
  have he := (mem_filter.mp hk).2
  exact ⟨k, fun j => (hi j (mem_univ _)).trans he.ge,
    fun j h => hm j (mem_filter.mpr ⟨mem_univ _,h.trans he⟩)⟩

omit [NeZero n] in
theorem trial_cont (x : Data n) (i : ZMod n) : Continuous (fun t => trial x t i) :=
  continuous_const.add (continuous_id'.mul continuous_const)

theorem loss_cont (x : Data n) (D : Finset (ZMod n)) :
    Continuous (fun t => loss (trial x t) D) := by
  unfold loss past
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((trial_cont x i).pow 2).add
    ((continuous_const.mul (trial_cont x i)).mul
      (continuous_finsetSum _ fun j _ => trial_cont _ _))

theorem trial_mesh (hx : ∑ i, x i = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), Mesh (trial x t) := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < trial x t i := by
    refine eventually_all.mpr fun i =>
      tendsto_const_nhds.eventually_lt (trial_cont x i).continuousAt ?_
    simp [trial, npos n]
  refine he.mono fun t ht => ⟨fun i => (ht i).le, ?_⟩
  unfold trial
  rw [sum_add_distrib, ← mul_sum, hx, mul_zero, add_zero]
  exact (grid_mesh n).2

theorem inactive {D : Finset (ZMod n)} (hd : d < n) (hp : 0 < d)
    (hc : D.card ≤ d) (hi : ∀ i, D ≠ block i d) :
    loss (grid n) D < best n d := by
  have h : count D < d*(d+1) := by
    by_contra! h
    obtain ⟨i,_,ha⟩ := (count_bound hd hc).2 hp h
    exact hi _ (back_block hd hc ha)
  rw [grid_loss, best]
  exact div_lt_div_of_pos_right (add_lt_add_right (by exact_mod_cast h) _)
    (pow_pos (npos n) _)

omit [NeZero n] in
theorem window_scale (x : Data n) (a : ℝ) (i : ZMod n) (l : ℕ) :
    window (fun j => a*x j) i l = a * window x i l := (mul_sum _ _ _).symm

theorem residual_scale (x : Data n) (a : ℝ) (i : ZMod n) (d : ℕ) :
    residual (fun j => a*x j) i d = a^2 * residual x i d := by
  unfold residual energy
  simp only [mul_pow, ← mul_sum, window_scale]
  ring

theorem burst_trial {t : ℝ} (ht : Mesh (trial x t)) (i : ZMod n) (d : ℕ) :
    burst (trial x t) i d = best n d + t * (slope x d i + t * residual x i d) := by
  have he : dev (trial x t) = fun j => t*x j := by funext j; simp [dev,trial]
  rw [burst_center ht, he, residual_scale, window_scale, slope]
  ring

theorem leading {i : ZMod n} (hi : Leads x d i) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → ∀ j,
      slope x d j + t * residual x j d ≤ slope x d i + t * residual x i d := by
  have h (j) : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t →
      slope x d j + t * residual x j d ≤ slope x d i + t * residual x i d := by
    rcases (hi.1 j).eq_or_lt with hj | hj
    · exact Eventually.of_forall fun _ ht =>
        add_le_add hj.le (mul_le_mul_of_nonneg_left (hi.2 j hj) ht)
    have hc (k) : Continuous (fun t : ℝ => slope x d k + t * residual x k d) :=
      continuous_const.add (continuous_id'.mul continuous_const)
    have he := (hc j).continuousAt.eventually_lt (hc i).continuousAt (x₀ := (0 : ℝ)) (by simpa using hj)
    exact he.mono fun _ ht _ => ht.le
  exact (eventually_all.mpr h).mono fun _ ht h0 j => ht j h0

theorem ray_law (hx : ∑ i, x i = 0) (hp : 0 < d) (hd : d < n)
    {i : ZMod n} (hi : Leads x d i) :
    ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → Mesh (trial x t) ∧
      worst (trial x t) d = best n d + t * (slope x d i + t * residual x i d) := by
  have h₁ : ∀ᶠ t in 𝓝 (0:ℝ), ∀ D : Finset (ZMod n),
      D.card ≤ d → (∀ j, D ≠ block j d) → loss (trial x t) D < best n d := by
    refine eventually_all.mpr fun D => ?_
    by_cases h : D.card ≤ d ∧ (∀ j, D ≠ block j d)
    · have h0 : trial x 0 = grid n := by funext; simp [trial, grid]
      have hu : loss (trial x 0) D < best n d := by rw [h0]; exact inactive hd hp h.1 h.2
      exact ((loss_cont x D).continuousAt.eventually_lt tendsto_const_nhds hu).mono
        fun _ ht _ _ => ht
    exact Eventually.of_forall fun _ hD hne => (h ⟨hD,hne⟩).elim
  filter_upwards [trial_mesh hx, leading hi, h₁] with t ht he ht'
  intro h0
  refine ⟨ht, ?_⟩
  rw [← burst_trial ht, ← burst_loss hd]
  refine le_antisymm ?_ (loss_le _ (block_card _ hd).le)
  obtain ⟨D,hD,hmax⟩ := worst_witness (trial x t) d
  by_cases h : ∃ j, D = block j d
  · obtain ⟨j,rfl⟩ := h
    rw [hmax, burst_loss hd, burst_loss hd, burst_trial ht, burst_trial ht]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (he h0 j) h0) _
  exact ((ht' D hD (not_exists.mp h)).not_ge (hmax ▸ best_le ht hd)).elim

end Robust
