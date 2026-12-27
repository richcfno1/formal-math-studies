import Moments
import Bypass

/-! Exact values for a tour with a random shortcut at one vertex. -/

namespace Kemeny

open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {f g : V → V} {q : ℝ}

/-- Follow the tour, except that with probability `q` at `i` we skip its successor. -/
def bypass (f : V → V) (i : V) (q : ℝ) (x y : V) : ℝ :=
  (if f x = y then 1 - q else 0) + (if change f i (f (f i)) x = y then q else 0)

theorem bypass_law (f : V → V) (i : V) (hq : 0 ≤ q) (h1 : q ≤ 1) :
    Law (bypass f i q) := by
  constructor
  · intro x y
    unfold bypass
    apply add_nonneg <;> split <;> linarith
  · intro x
    simp [bypass, sum_add_distrib]

/-- Both maps agree away from `i`, so independent sampling only randomizes that row. -/
theorem bypass_wt (f g : V → V) (i : V) (q : ℝ) :
    wt (bypass f i q) g =
      (if f = g then 1 - q else 0) + (if change f i (f (f i)) = g then q else 0) := by
  unfold wt
  by_cases h : ∀ x, x ≠ i → f x = g x
  · have hfg : f = g ↔ f i = g i :=
      ⟨fun e => congrFun e i, fun e => funext fun x =>
        if hx : x = i then hx.symm ▸ e else h x hx⟩
    have hcg : change f i (f (f i)) = g ↔ change f i (f (f i)) i = g i := by
      refine ⟨fun e => congrFun e i, fun e => ?_⟩
      funext x
      by_cases hx : x = i
      · exact hx.symm ▸ e
      · exact (change_ne hx _ _).trans (h x hx)
    rw [prod_eq_single i, if_congr hfg rfl rfl, if_congr hcg rfl rfl]
    · rfl
    · intro x _ hx
      simp [bypass, change_ne hx, h x hx]
    · simp
  · push Not at h
    obtain ⟨x, hx, hne⟩ := h
    have hfg : f ≠ g := fun e => hne (congrFun e x)
    have hcg : change f i (f (f i)) ≠ g := fun e =>
      hne ((change_ne hx _ _).symm.trans (congrFun e x))
    rw [ite_eq_right hfg, ite_eq_right hcg, zero_add]
    exact prod_eq_zero (mem_univ x) (by simp [bypass, change_ne hx, hne])

theorem bypass_mean (f : V → V) (i : V) (q : ℝ) (A : (V → V) → ℝ) :
    ∑ g, wt (bypass f i q) g * A g = (1 - q) * A f + q * A (change f i (f (f i))) := by
  simp [bypass_wt, add_mul, sum_add_distrib, ite_mul]

theorem bypass_oneMass (hf : Tour f) (i : V) (hn : 2 ≤ Fintype.card V) (q : ℝ) :
    oneMass (bypass f i q) = Fintype.card V - q := by
  have hn' : 1 ≤ Fintype.card V := by omega
  rw [oneMass, bypass_mean f i q (fun g => ((roots g).card : ℝ))]
  rw [show roots f = univ from hf, change, bypass_roots hf i hn,
    card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub hn', Nat.cast_one]
  ring

theorem bypass_twoMass (hf : Tour f) (i : V) (hn : 2 ≤ Fintype.card V) (q : ℝ) :
    twoMass (bypass f i q) = (Fintype.card V : ℝ) * (Fintype.card V - 1 : ℝ) := by
  have hn' : 1 ≤ Fintype.card V := by omega
  have hr : (roots f).Nonempty := ⟨i, hf.symm ▸ mem_univ i⟩
  have hc : (roots (change f i (f (f i)))).Nonempty := ⟨i, change_root hf i _⟩
  rw [twoMass, bypass_mean f i q pairs, pairs_eq hr, pairs_eq hc,
    show roots f = univ from hf, change, bypass_roots hf i hn,
    card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub hn', Nat.cast_one]
  ring

theorem bypass_excess (hf : Tour f) (i : V) (hn : 2 ≤ Fintype.card V) (h1 : q ≤ 1) :
    excess (bypass f i q) = (Fintype.card V - 1 : ℝ) * q / (Fintype.card V - q) := by
  have hn' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hpos : 0 < (Fintype.card V : ℝ) - q := by linarith
  rw [excess, bypass_oneMass hf i hn, bypass_twoMass hf i hn]
  field_simp
  ring

theorem bypass_unique (hf : Tour f) (i : V) (hn : 2 ≤ Fintype.card V)
    (hg : Tour g) (hw : 0 < wt (bypass f i q) g) : g = f := by
  have hc : change f i (f (f i)) ≠ g := by
    intro he
    have hr : f i ∈ roots g := hg.symm ▸ mem_univ _
    rw [← he] at hr
    exact change_omits hf (bypass_ne hf i hn) hr
  by_contra hne
  rw [bypass_wt, ite_eq_right (Ne.symm hne), ite_eq_right hc, add_zero] at hw
  exact lt_irrefl _ hw

/-- This lower bound applies even to tours containing a zero-probability edge. -/
theorem bypass_error (hf : Tour f) (i : V) (hn : 2 ≤ Fintype.card V) (h1 : q ≤ 1)
    (hg : Tour g) : ∃ x, q ≤ 1 - bypass f i q x (g x) := by
  by_contra! h
  have hw : 0 < wt (bypass f i q) g := prod_pos fun x _ => by linarith [h x]
  obtain rfl := bypass_unique hf i hn hg hw
  have he := h i
  simp [bypass, bypass_ne hf i hn] at he

end
end Kemeny
