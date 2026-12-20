import Lift

noncomputable section
namespace Cera
open Finset Filter Topology

variable {D : ℕ → ℕ} {p i j : ℕ}

def BoundedJump (D : ℕ → ℕ) (p : ℕ) : Prop := ∀ i, D (i+1) ≤ p*D i

theorem Tower.select (h : Tower D) (hb : BoundedJump D p) (j : ℕ) :
    ∃ k > j, 8*D j ≤ D k ∧ D k ≤ 8*p*D j := by
  let k := Nat.find (h.large j)
  obtain ⟨hk,he⟩ : j < k ∧ 8*D j ≤ D k := Nat.find_spec (h.large j)
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hx : D a ≤ 8*D j := by
    by_cases hja : j < a
    · exact le_of_not_ge (fun hu => Nat.find_min (h.large j)
        (show a < k by omega) ⟨hja,hu⟩)
    · rw [show a = j by omega];omega
  refine ⟨k,hk,he,?_⟩
  rw [ha]
  exact (hb _).trans ((Nat.mul_le_mul_left _ hx).trans_eq (by ring))

theorem Tower.short_window (h : Tower D) (hb : BoundedJump D p) (i r : ℕ) :
    ∃ j ≥ i, D j ≤ (8*p)^r * D i ∧
      ∑ n ∈ range (D j), misses D i j n ≤ (3/4:ℝ)^r*D j := by
  induction r with
  | zero =>
    refine ⟨i,le_rfl,by simp,?_⟩
    simpa only [card_range,nsmul_eq_mul,pow_zero,one_mul,mul_one] using
      sum_le_card_nsmul (range (D i)) (misses D i i) 1 (fun _ _ => mark_le_one _)
  | succ r ih =>
    obtain ⟨j,hj,hd,he⟩ := ih
    obtain ⟨k,hk,h₁,h₂⟩ := h.select hb j
    refine ⟨k,hj.trans hk.le,?_,?_⟩
    · exact h₂.trans ((Nat.mul_le_mul_left _ hd).trans_eq (by ring))
    · rw [pow_succ]
      exact h.contract_at hj hk h₁ _ he

theorem Tower.windows (h : Tower D) (hb : BoundedJump D p) (K r : ℕ) :
    ∃ i, D i ≤ ((8*p)^(r+1))^K * D 0 ∧
      ∀ N ≥ D i, ∑ n ∈ range N, shortfall D K i n ≤ 2*K*(3/4:ℝ)^r*N := by
  induction K with
  | zero =>
    refine ⟨0,by simp,?_⟩
    intro N _
    simp [shortfall,mark]
  | succ K ih =>
    obtain ⟨i,hi,h₁⟩ := ih
    obtain ⟨j,hj,hd,he⟩ := h.short_window hb i r
    refine ⟨j+1,?_,?_⟩
    · calc
        _ ≤ p * D j := hb j
        _ ≤ 8*p * ((8*p)^r * (((8*p)^(r+1))^K * D 0)) :=
          Nat.mul_le_mul (by omega) (hd.trans (Nat.mul_le_mul_left _ hi))
        _ = _ := by rw [pow_succ _ K];ring
    · intro N hN
      have hi' : D i ≤ N :=
        (Nat.le_of_dvd (h.pos _) (h.chain _ _ (show i ≤ j+1 by omega))).trans hN
      have hj' : D j ≤ N :=
        (Nat.le_of_dvd (h.pos _) (h.chain _ _ (Nat.le_succ j))).trans hN
      have h₂ := h.transfer i j N hj' (show 0 < 2*(3/4:ℝ)^r by positivity)
        (by rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)];exact he)
      have h₃ (n : ℕ) : shortfall D (K+1) (j+1) n ≤ shortfall D K i n + misses D i j n := by
        apply mark_union
        rw [← sum_range_add_sum_Ico _ (show i ≤ j+1 by omega)]
        omega
      refine (sum_le_sum (s:=range N) fun n _ => h₃ n).trans ?_
      rw [sum_add_distrib,Nat.cast_succ]
      linarith only [h₁ N hi',h₂]

end Cera
