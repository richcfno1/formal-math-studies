import Channels
import Binary

open Finset Real
open scoped Classical
noncomputable section
namespace Kinetic
variable {I : Type*} [Fintype I]
variable {s : Setup I} {P Q : I → ℝ} {W : I → Channel} {t : ℝ}

def cell (x y : ℝ) := x * log (x / y) - x + y
def kl (P Q : I → ℝ) := ∑ i, P i * log (P i / Q i)

theorem cell_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ cell x y := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [← inv_div x y, log_inv, inv_div] at h
  have hh := mul_le_mul_of_nonneg_left h hx.le
  rw [mul_sub, mul_div_cancel₀ _ hx.ne'] at hh
  unfold cell
  linarith

theorem cell_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : cell x y = 0 ↔ x = y := by
  constructor
  · intro h
    by_contra hn
    have hh := log_lt_sub_one_of_pos (div_pos hy hx) (by
      rw [Ne, div_eq_iff hx.ne', one_mul]; exact Ne.symm hn)
    rw [← inv_div x y, log_inv, inv_div] at hh
    have hm := mul_lt_mul_of_pos_left hh hx
    rw [mul_sub, mul_div_cancel₀ _ hx.ne'] at hm
    unfold cell at h
    linarith
  · rintro rfl
    simp [cell, hx.ne']

theorem kl_cells (hp : prob P) (hq : prob Q) :
    kl P Q = ∑ i, cell (P i) (Q i) := by
  simp only [kl, cell, sum_add_distrib, sum_sub_distrib, hp.2, hq.2, sub_add_cancel]

theorem kl_nonneg (hp : prob P) (hq : prob Q) : 0 ≤ kl P Q := by
  rw [kl_cells hp hq]
  exact sum_nonneg fun i _ => cell_nonneg (hp.1 i) (hq.1 i)

theorem kl_zero (hp : prob P) (hq : prob Q) : kl P Q = 0 ↔ P = Q := by
  rw [kl_cells hp hq, sum_eq_zero_iff_of_nonneg (fun i _ => cell_nonneg (hp.1 i) (hq.1 i))]
  simp only [mem_univ, forall_const, cell_zero (hp.1 _) (hq.1 _), funext_iff]

theorem kl_self (P : I → ℝ) : kl P P = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases h : P i = 0 <;> simp [h]

theorem kl_range_forward (hp : prob P) (hq : prob Q) :
    (kl P Q = 0 ∧ kl Q P = 0) ∨ (0 < kl P Q ∧ 0 < kl Q P) := by
  by_cases h : P = Q
  · rw [h, kl_self]
    exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨(kl_nonneg hp hq).lt_of_ne (Ne.symm (mt (kl_zero hp hq).mp h)),
      (kl_nonneg hq hp).lt_of_ne (Ne.symm (mt (kl_zero hq hp).mp (Ne.symm h)))⟩

def pair (p : ℝ) (i : Bool) : ℝ := if i then p else 1 - p

theorem pair_prob {p : ℝ} (h : 0 < p) (hp : p < 1) : prob (pair p) := by
  constructor
  · intro i
    unfold pair
    split
    · exact h
    · exact sub_pos.mpr hp
  · simp [pair]

theorem pair_kl (p q : ℝ) : kl (pair p) (pair q) = binary p q := by
  simp [kl, pair, binary]

theorem kl_range {A B : ℝ} :
    (∃ P Q : Bool → ℝ, prob P ∧ prob Q ∧ kl P Q = A ∧ kl Q P = B) ↔
    (A = 0 ∧ B = 0) ∨ (0 < A ∧ 0 < B) := by
  constructor
  · rintro ⟨P,Q,hp,hq,rfl,rfl⟩
    exact kl_range_forward hp hq
  · rintro (⟨rfl,rfl⟩ | ⟨ha,hb⟩)
    · have hp := pair_prob (p := 1 / 2) (by norm_num) (by norm_num)
      exact ⟨_, _, hp, hp, kl_self _, kl_self _⟩
    · obtain ⟨p,q,hp,h,hq,ha',hb'⟩ := binary_realization ha hb
      exact ⟨_, _, pair_prob hp (h.trans hq), pair_prob (hp.trans h) hq,
        (pair_kl p q).trans ha', (pair_kl q p).trans hb'⟩

end Kinetic
