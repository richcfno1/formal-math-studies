import Target
import Contract
import Nearby

noncomputable section
namespace Prony
open Finset

variable {n : ℕ} {x a v : Fin n → ℝ} {m p q : ℕ → ℝ} {L U : ℝ}

variable {y b : Fin n → ℝ} {d : ℕ → ℝ} {z e t : ℝ}

/-- An attained minimum among all nonnegative dilations of the given widths. -/
def Best (n : ℕ) (L U : ℝ) (m d : ℕ → ℝ) (z e : ℝ) : Prop :=
  0 ≤ e ∧ Hit n L U m (scaled e d) z ∧
    ∀ r : ℝ, 0 ≤ r → Hit n L U m (scaled r d) z → e ≤ r

def AtCorner (m d p : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ k, k < 2*n → p k = low m d k) ∨ (∀ k, k < 2*n → p k = high m d k)

theorem blend_diff {r : ℝ} (hr : 0 < r) (h : ¬ ∀ k, k < 2*n → p k = q k) :
    ∃ k, k < 2*n ∧ blend r p q k ≠ p k := by
  push Not at h
  obtain ⟨k, hk, hne⟩ := h
  refine ⟨k, hk, fun he => mul_ne_zero hr.ne' (sub_ne_zero.mpr hne) ?_⟩
  unfold blend at he
  linarith

/-- Even without feasibility of the entire box, a noncorner observation
admitting an interior rule can be improved while retaining any given one of its nodes. -/
theorem improve (hL : 0 ≤ L) (hd : ∀ k, k < 2*n → 0 ≤ d k) (he : 0 < e)
    (hx : Rule L U p x a) (hp : Box n m (scaled e d) p)
    (h : ¬ AtCorner m (scaled e d) p n) (i : Fin n) :
    ∃ s, 0 ≤ s ∧ s < e ∧ Hit n L U m (scaled s d) (x i) := by
  obtain ⟨δ, hδ, hb⟩ := open_box hL hx (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨r, hr, hl, hu⟩ :=
    small_blend n p (low m (scaled e d)) (high m (scaled e d)) hδ
  obtain ⟨u, c, hc⟩ := hb _ hl
  obtain ⟨v, g, hg⟩ := hb _ hu
  have hao := box_alt.mp hp
  have hlo := (blend_alt hao.1 hr.1).1
  have hhi := (blend_alt hao.2 hr.1).2
  have hleft : u i < x i :=
    node_lt hL hc hx hlo (blend_diff hr.1 (fun he => h (.inl he))) i
  obtain ⟨k, hk, hne⟩ := blend_diff (p := p) (q := high m (scaled e d)) (n := n)
    hr.1 (fun he => h (.inr he))
  have hright : x i < v i := node_lt hL hx hg hhi ⟨k, hk, hne.symm⟩ i
  obtain ⟨t, ht, w, f, hw, hi⟩ := local_bracket hL hc hg i hleft.le hright.le
  have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · apply ht.1.lt_of_ne
      intro heq
      subst t
      simp only [sub_zero, one_mul, zero_mul, add_zero] at hw
      exact hleft.ne ((congrFun (rule_unique hL hc hw (fun _ _ => rfl)).1 i).trans hi)
    · apply ht.2.lt_of_ne
      intro heq
      subst t
      simp only [sub_self, zero_mul, one_mul, zero_add] at hw
      exact hright.ne (hi.symm.trans (congrFun (rule_unique hL hw hg (fun _ _ => rfl)).1 i))
  obtain ⟨s, hs, hse, hs'⟩ := contract hd hp he hr ht'
  exact ⟨s, hs, hse, _, w, f, i, hs', hw, hi⟩

theorem corner_rigid (hL : 0 ≤ L) (hx : Rule L U p x a)
    (hc : AtCorner m d p n) (hy : Rule L U q y b)
    (hq : Box n m d q) (i j : Fin n) (hs : x i = y j) :
    (∀ k, k < 2*n → p k = q k) ∧ x = y ∧ a = b := by
  rcases hc with hl | hu
  · refine shared_rigidity hL hx hy ?_ i j hs
    intro k hk
    rw [hl k hk]
    exact (box_alt.mp hq).1 k hk
  · have h : Alt n q p := by
      intro k hk
      rw [hu k hk]
      exact (box_alt.mp hq).2 k hk
    obtain ⟨ho, h₁, h₂⟩ := shared_rigidity hL hy hx h j i hs.symm
    exact ⟨fun k hk => (ho k hk).symm, h₁.symm, h₂.symm⟩

theorem corner_distance (hc : AtCorner m (scaled e d) p n) (he : 0 ≤ e)
    {k : ℕ} (hk : k < 2*n) (hd : 0 ≤ d k) :
    |m k - p k| = e * d k := by
  rcases hc with h | h <;>
    simp [h k hk, low, high, scaled, abs_mul, abs_pow, abs_of_nonneg he, abs_of_nonneg hd]

/-- A criterion for global optimality, for a rule already in the box.
No admissibility assumption on the center or any other observation is made. -/
theorem best_iff_corner (hL : 0 ≤ L) (hd : ∀ k, k < 2*n → 0 ≤ d k)
    (hd' : ∃ k, k < 2*n ∧ 0 < d k) (he : 0 ≤ e)
    (hx : Rule L U p x a) (hp : Box n m (scaled e d) p) (i : Fin n) :
    Best n L U m d (x i) e ↔ AtCorner m (scaled e d) p n := by
  constructor
  · intro h
    rcases he.eq_or_lt with heq | hpos
    · subst e
      left
      intro k hk
      have hz := hp k hk
      simp [scaled] at hz
      simpa [low, scaled] using (sub_eq_zero.mp hz).symm
    by_contra hc
    obtain ⟨s, hs, hse, hh⟩ := improve hL hd hpos hx hp hc i
    exact hse.not_ge (h.2.2 s hs hh)
  · intro hc
    refine ⟨he, ⟨_, x, a, i, hp, hx, rfl⟩, ?_⟩
    rintro r _ ⟨q, y, b, j, hq, hy, hj⟩
    by_contra! hlt
    have hq' : Box n m (scaled e d) q := fun k hk =>
      (hq k hk).trans (mul_le_mul_of_nonneg_right hlt.le (hd k hk))
    obtain ⟨k, hk, hdk⟩ := hd'
    have hobs := (corner_rigid hL hx hc hy hq' i j hj.symm).1 k hk
    have heq := corner_distance hc he hk hdk.le
    rw [hobs] at heq
    exact (mul_lt_mul_of_pos_right hlt hdk).not_ge (heq.ge.trans (hq k hk))

end Prony
