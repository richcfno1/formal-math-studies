import Transversality

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B : Tech J} {c q : J → ℝ} {d : ℝ}

variable {g u b x z : J → ℝ} {y : ℕ → J → ℝ}

theorem strict_overtaking (hA : Interior A) (hc : Positive c) (hd : Patient d)
    (hq : Resolves A c d q) (hx : Inside b x) (he : Euler b c q x)
    (hy : Legal b y) (hne : y ≠ repeatShare x) (g u : J → ℝ) :
    Beats A g u b c d (repeatShare x) y := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ht
  have h := slack_cert hA hc hq hx hy he g u
  let Δ := d^t * slack A g u b c q x d y t
  have hΔ : 0 < Δ := mul_pos (pow_pos hd.1 t) ((h t).2 j hj)
  have heps := half_pos hΔ
  refine ⟨Δ/2, heps, ?_⟩
  filter_upwards [eventually_gt_atTop t,
    terminal_small hA (shadow_positive hA hc hd hq) hd hx hy heps] with n hn hsmall
  have lower : Δ ≤ ∑ a ∈ range n, d^a * slack A g u b c q x d y a :=
    single_le_sum (f := fun a => d^a * slack A g u b c q x d y a)
      (fun a _ => mul_nonneg (pow_nonneg hd.1.le a) (h a).1) (mem_range.mpr hn)
  linarith [regret_formula A g u b c q x d y n]

theorem euler_optimal (hA : Interior A) (hc : Positive c) (hd : Patient d)
    (hq : Resolves A c d q) (hx : Inside b x) (he : Euler b c q x) :
    Optimal A g b c d x := by
  intro u y hy
  by_cases h : y = repeatShare x
  · rw [h]
    exact fun hb => beats_asymmetric hb hb
  exact beats_asymmetric (strict_overtaking hA hc hd hq hx he hy h g u)

def reply (b c q : J → ℝ) : J → ℝ := fun j => c j * b j / q j

theorem reply_inside (hA : Interior A) (hc : Positive c) (hd : Patient d)
    (hq : Resolves A c d q) (hb : Positive b) :
    Inside b (reply b c q) ∧ Euler b c q (reply b c q) := by
  have hp := shadow_positive hA hc hd hq
  refine ⟨⟨fun j => div_pos (mul_pos (hc j) (hb j)) (hp j), ?_⟩, ?_⟩
  · intro j
    apply sub_pos.mpr
    rw [reply, div_lt_iff₀ (hp j), mul_comm]
    exact mul_lt_mul_of_pos_left (sub_pos.mp (premium_positive hA hc hd hq j)) (hb j)
  · intro j
    unfold reply
    have hj := (hp j).ne'
    field_simp

theorem optimal_iff (hA : Interior A) (hc : Positive c) (hd : Patient d)
    (hq : Resolves A c d q) (hx : Inside b x) :
    Optimal A g b c d x ↔ Euler b c q x := by
  refine ⟨?_, euler_optimal hA hc hd hq hx⟩
  intro h
  have hb : Positive b := fun j => (hx.1 j).trans (sub_pos.mp (hx.2 j))
  obtain ⟨hr,he⟩ := reply_inside hA hc hd hq hb
  by_contra hn
  have hne : repeatShare x ≠ repeatShare (reply b c q) := by
    intro e
    have eq : x = reply b c q := congrFun e 0
    exact hn (eq.symm ▸ he)
  exact h 0 _ (fun _ => hr) (strict_overtaking hA hc hd hq hr he (fun _ => hx) hne g 0)

end Commons
