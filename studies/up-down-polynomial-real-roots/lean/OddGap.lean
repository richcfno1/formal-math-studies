import Classify

noncomputable section
namespace Up
open Polynomial Finset

variable {r d : ℕ} {x y : ℝ}

theorem neg_mono (r d : ℕ) (u : x < y) (v : y ≤ 0) : hill r d x < hill r d y := by
  have p : x < r+(1:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have q : y < r+(1:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
  unfold hill
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right u (prod_pos (fun i _ => factor p i)))
  exact mul_le_mul_of_nonpos_left
    (prod_le_prod₀ (fun i _ => (factor q i).le) (fun _ _ => sub_le_sub_left u.le _)) v

theorem odd_gap (r : ℕ) (h : Odd d) :
    ∃ x : ℝ, -1 ≤ x ∧ x < 0 ∧ (x = -1 ↔ r = 0 ∨ d = 1) ∧
      (x ≠ -1 → Irrational x) ∧
      ∀ y : ℝ, value r d y = height r d ↔ y = x ∨ y = r+d+1 := by
  have t := height_pos r d
  obtain ⟨l,p⟩ := negative_unit r d (show 1 ≤ d by obtain ⟨k,hk⟩ := h; omega)
  obtain ⟨x,⟨a,b⟩,e⟩ := intermediate_value_Icc (show (-1:ℝ) ≤ 0 by norm_num)
    (continuous_hill r d).continuousOn (show -height r d ∈ Set.Icc (hill r d (-1))
      (hill r d 0) from ⟨by linarith,by simp [hill,t.le]⟩)
  have q : x < 0 := lt_of_le_of_ne b (by
    rintro rfl
    simp [hill,t.ne'] at e)
  have u : value r d x = height r d := by rw [left_value,h.neg_pow,one_pow,e]; ring
  refine ⟨x,a,q,?_,?_,?_⟩
  · refine ⟨fun g => p.mp (by rw [← g,e,neg_neg]), ?_⟩
    intro g
    have w := p.mpr g
    exact le_antisymm (le_of_not_gt (fun z => by linarith [neg_mono r d z b])) a
  · intro g
    exact irrational_between (a := -1) u (by push_cast; exact lt_of_le_of_ne a g.symm)
      (by simpa using q)
  intro y
  refine ⟨?_, ?_⟩
  · intro g
    by_cases v : r+1 ≤ y
    · exact Or.inr (right_unique v g)
    have j : y < r+1 := lt_of_not_ge v
    rw [left_value,h.neg_pow,one_pow,neg_one_mul] at g
    have k : y < 0 := by
      by_contra! k
      have m : 0 ≤ hill r d y := mul_nonneg k (prod_pos (fun i _ => factor j i)).le
      linarith
    left
    rcases lt_trichotomy y x with m|m|m
    · linarith [neg_mono r d m b]
    · exact m
    linarith [neg_mono r d m k.le]
  rintro (rfl|rfl)
  · exact u
  exact at_top _ _
end Up
