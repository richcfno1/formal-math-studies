import Tail

/-! # The first link admits a sharper alternative -/

namespace Trigger
open Finset
noncomputable section
variable {α : Type} [LinearOrder α]

theorem three_steps (n x : ℕ) (a : (2:ℝ)^(n+3) ≤ 12 * x) (b : 8 * (x:ℝ) ≤ (2:ℝ)^(n+3)) :
    7/3 * (x:ℝ) + (2:ℝ)^(n+3) / 8 ≤ profile (n+3) x ∨
    3 * (2:ℝ)^(n+3) / 8 ≤ profile (n+3) x := by
  have hp : (2:ℝ)^(n+3) = (2:ℝ)^n * 8 := by rw [pow_add]; norm_num
  have hx : (x:ℝ) ≤ (2:ℝ)^n := by linarith
  have h₁ : (x:ℝ) ≤ (2:ℝ)^(n+1) := by rw [pow_succ]; linarith
  have h₂ : (x:ℝ) ≤ (2:ℝ)^(n+2) := by rw [pow_succ]; linarith
  let y := 2^n - x
  have hy : (y:ℝ) = (2:ℝ)^n - x := by
    unfold y
    rw [Nat.cast_sub (show x ≤ 2^n by exact_mod_cast hx)]
    push_cast
    rfl
  have h : 3 * (y:ℝ) ≤ (2:ℝ)^n := by linarith
  have hy' : profile n x = profile n y := by rw [hy,edge_symm]
  rw [edge_lower h₂,edge_lower h₁,edge_lower hx,hy']
  by_cases c : 6 * (y:ℝ) ≤ (2:ℝ)^n
  · have d := (scaled_profile n y 1 (by norm_num; linarith)).1
    norm_num at d
    exact .inr (by linarith)
  have d := third_band n y h (by linarith)
  have e := (scaled_profile n y 0 (by norm_num; linarith)).1
  norm_num at e
  exact .inl (by linarith)

theorem first_layer {V : Finset α} {F : Finset (Finset α)}
    (hv : 3 ≤ V.card) (hf : F ⊆ V.powerset) (ht : tiny V F) (hu : UC F) :
    7/3 * (F.card:ℝ) - 5 * (2:ℝ)^V.card / 24 ≤ mass V F ∨
    (2:ℝ)^V.card / 24 ≤ mass V F := by
  have y := (layer_bound_all hf ht hu).2.2.2.1
  by_cases a : (2:ℝ)^V.card ≤ 12 * F.card
  · by_cases b : 8 * (F.card:ℝ) ≤ (2:ℝ)^V.card
    · obtain ⟨G,hg,hg',sz,h,hh,hb⟩ := raise_family hf hu
      have p := cube_edge V G hg hg'
      rw [sz,hb] at p
      have c : (∑ x ∈ F, (2:ℝ) ^ h x) ≤ ((Up V F).card : ℝ) := by exact_mod_cast hh
      unfold tiny at ht
      have g := layer_sum F h 1 ((2:ℝ)^V.card) (by linarith)
      norm_num at g
      have s := three_steps (V.card-3) F.card
      rw [Nat.sub_add_cancel hv] at s
      rcases s a b with t|t
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    · exact .inr (by linarith)
  · exact .inl (by linarith)

end
end Trigger
