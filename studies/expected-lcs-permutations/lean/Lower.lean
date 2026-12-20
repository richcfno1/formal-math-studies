import Triples
import Mathlib.Tactic.Ring

namespace Permutations

/-- A polynomial form of the arithmetic–geometric mean inequality. -/
theorem mean3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*(b*c) ≤ ((a+b+c)/3)^3 := by
  have h : 0 ≤ (a+b-2*c)^2*(4*a+4*b+c) + 27*c*(a-b)^2 := by positivity
  linarith

theorem some_le {A : Type} [Fintype A] {q : A → ℝ} (h : Probability q) (f : A → ℝ) :
    ∃ i, f i ≤ ∑ j, q j * f j := by
  by_contra! hlt
  let m := ∑ j, q j * f j
  obtain ⟨i,hi,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (f := q) (s := Finset.univ) (by rw [h.2]; exact one_ne_zero)
  have he : ∑ j, q j * m < ∑ j, q j * f j :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hlt j).le (h.1 j))
      ⟨i,hi,mul_lt_mul_of_pos_left (hlt i) (lt_of_le_of_ne (h.1 i) (Ne.symm ne))⟩
  rw [← Finset.sum_mul,h.2,one_mul] at he
  exact lt_irrefl _ he

theorem some_three {A : Type} [Fintype A] {q : A → ℝ} (h : Probability q)
    (f : A → A → ℝ) :
    ∃ a b c, f a b + f a c + f b c ≤
      3 * ∑ i, ∑ j, q i * q j * f i j := by
  let g (a : A) := ∑ b, q b * f a b
  have avg : ∑ i, ∑ j, q i * q j * f i j = ∑ i, q i * g i := by
    simp only [g,Finset.mul_sum, mul_assoc]
  obtain ⟨a,ha⟩ := some_le h g
  obtain ⟨b,hb⟩ := some_le h (fun b => f a b + g b)
  obtain ⟨c,hc⟩ := some_le h (fun c => f a c + f b c)
  simp only [mul_add,Finset.sum_add_distrib] at hb hc
  rw [avg]
  refine ⟨a,b,c,?_⟩
  change f a b + g b ≤ g a + ∑ j, q j * g j at hb
  change f a c + f b c ≤ g a + g b at hc
  linarith

/-- A universal lower bound, including arbitrary ties in the sampling law. -/
theorem lower {n : ℕ} {q : Perm n → ℝ} (h : Probability q) :
    (n : ℝ) ≤ (expected q)^3 := by
  obtain ⟨π,τ,σ,e⟩ := some_three h (fun a b => (lcs a b : ℝ))
  have u := mean3 (Nat.cast_nonneg (α := ℝ) (lcs π τ)) (Nat.cast_nonneg (lcs π σ))
    (Nat.cast_nonneg (lcs τ σ))
  have v : (n : ℝ) ≤ (lcs π τ : ℝ) * (lcs π σ * (lcs τ σ : ℝ)) := by
    exact_mod_cast triple π τ σ
  refine v.trans (u.trans (pow_le_pow_left₀ (by positivity) ?_ 3))
  unfold expected
  linarith

end Permutations
