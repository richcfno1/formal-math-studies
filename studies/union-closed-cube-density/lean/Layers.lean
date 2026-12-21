import Profile
import Reimer
import EdgeIso

/-! # Affine estimates when the upward closure has density at most one third -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α]

def Lines (x u e : ℝ) : Prop :=
  4*x - 2*u/3 ≤ e ∧ 10*x/3 - u/2 ≤ e ∧ 7*x/3 - u/4 ≤ e ∧
  4*x/3 - u/8 ≤ e ∧ x/3 - u/16 ≤ e

theorem layer_cost (k j : ℕ) :
    2 * (k:ℝ) ≤ (2 * (j:ℝ)-2) + 2 / (2:ℝ)^j * (2:ℝ)^k := by
  induction j generalizing k with
  | zero =>
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      push_cast
      linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := k)]
  | succ j ih =>
    cases k with
    | zero =>
      push_cast
      have h : 0 ≤ 2 / (2:ℝ)^(j+1) := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) j]
    | succ k =>
      rw [pow_succ, pow_succ]
      push_cast
      rw [← div_div, mul_comm ((2:ℝ)^k), ← mul_assoc,
        div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      linarith [ih k]

omit [LinearOrder α] in
theorem layer_sum (F : Finset (Finset α)) (h : Finset α → ℕ) (j : ℕ) (u : ℝ)
    (hh : 3 * (∑ x ∈ F, (2:ℝ) ^ h x) ≤ u) :
    2 * (∑ x ∈ F, (h x:ℝ)) ≤
      (2*(j:ℝ)-2) * F.card + 2 / (2:ℝ)^j * (u/3) := by
  have b := sum_le_sum (s := F) (fun x _ => layer_cost (h x) j)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum, mul_comm (F.card:ℝ)] at b
  exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

theorem layer_lines (n x : ℕ) (e : ℝ) (h : 3 * (x:ℝ) ≤ (2:ℝ)^n)
    (b : ∀ j : ℕ, profile n x ≤ e + (2*(j:ℝ)-2)*x + 2/(2:ℝ)^j*((2:ℝ)^n/3)) :
    Lines x ((2:ℝ)^n) e := by
  have xp : (0:ℝ) ≤ x := by positivity
  unfold Lines
  by_cases h0 : (2:ℝ)^n ≤ 6 * x
  · obtain ⟨a,c⟩ := scaled_profile n x 0 (by norm_num; linarith)
    specialize c (by norm_num; linarith)
    specialize b 0
    norm_num at a b c
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  by_cases h1 : (2:ℝ)^n ≤ 12 * x
  · obtain ⟨a,c⟩ := scaled_profile n x 1 (by norm_num; linarith)
    specialize c (by norm_num; linarith)
    specialize b 1
    norm_num at a b c
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  by_cases h2 : (2:ℝ)^n ≤ 24 * x
  · obtain ⟨a,c⟩ := scaled_profile n x 2 (by norm_num; linarith)
    specialize c (by norm_num; linarith)
    specialize b 2
    norm_num at a b c
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  by_cases h3 : (2:ℝ)^n ≤ 48 * x
  · obtain ⟨a,c⟩ := scaled_profile n x 3 (by norm_num; linarith)
    specialize c (by norm_num; linarith)
    specialize b 3
    norm_num at a b c
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
  have a := (scaled_profile n x 4 (by norm_num; linarith)).1
  specialize b 4
  norm_num at a b
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem layer_bound_all {V : Finset α} {F : Finset (Finset α)}
    (hf : F ⊆ V.powerset) (ht : tiny V F) (hu : UC F) :
    Lines F.card ((2:ℝ)^V.card) (mass V F) := by
  have hle : F ⊆ Up V F := fun s hs => mem_filter.mpr ⟨hf hs,s,hs,Subset.rfl⟩
  have le : (F.card:ℝ) ≤ (Up V F).card := by exact_mod_cast card_le_card hle
  unfold tiny at ht
  obtain ⟨G,hg,hg',sz,h,hh,hb⟩ := raise_family hf hu
  have p := cube_edge V G hg hg'
  rw [sz, hb] at p
  have c : (∑ x ∈ F, (2:ℝ) ^ h x) ≤ ((Up V F).card : ℝ) := by exact_mod_cast hh
  apply layer_lines _ _ _ (by linarith)
  intro j
  linarith [layer_sum F h j ((2:ℝ)^V.card) (by linarith)]

end
end Trigger
