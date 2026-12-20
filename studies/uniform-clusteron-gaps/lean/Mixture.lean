import Harmonic

open Finset
namespace Clusteron
noncomputable section

variable {K : Type} [Field K]

def mix (c : ℚ →+* K) (n : ℕ) (h : State) (F : ℕ → ℕ → K) :=
  ∑ r ∈ Ico 1 n, ∑ d ∈ Ico 1 n, c (law n h d r) * F d r

theorem mix_final (c : ℚ →+* K) {n : ℕ} {h : State} (v : Valid n h)
    (e : choices n h = ∅) (F : ℕ → ℕ → K) :
    mix c n h F = F (depth h) (cut n h) := by
  have H := terminal_shape v e
  simp [mix,law_final v e,apply_ite,ite_mul,H.1,H.2.1]

theorem mix_step (c : ℚ →+* K) {n : ℕ} {h : State} (v : Valid n h)
    (e : choices n h ≠ ∅) (F : ℕ → ℕ → K) :
    mix c n h F = (∑ k ∈ choices n h, mix c n (move h k) F) / (choices n h).card := by
  unfold mix
  simp_rw [law_step v e,map_div₀,map_natCast,map_sum,div_mul_eq_mul_div,sum_mul]
  simp_rw [← sum_div]
  congr 1
  rw [sum_comm (s := choices n h)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem mixture [CharZero K] (c : ℚ →+* K) {w : ℤ → K} (hw : Resolvent w)
    {n : ℕ} {h : State} (v : Valid n h) :
    potential w n h = mix c n h (fun d r => kernel w n d r) := by
  refine valid_induction (P := fun h =>
    potential w n h = mix c n h (fun d r => kernel w n d r)) ?_ ?_ h v
  · intro h v e
    rw [mix_final c v e,final_value w v e]
  · intro h v e ih
    rw [mix_step c v e,← sum_congr rfl ih,harmonic hw v]
    have he : (choices n h).card ≠ 0 := card_ne_zero.mpr (ne_empty_iff_nonempty.mp e)
    exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr he)).symm

theorem mix_add (c : ℚ →+* K) (n : ℕ) (h : State) (F G : ℕ → ℕ → K) :
    mix c n h (fun d r => F d r + G d r) = mix c n h F + mix c n h G := by
  simp only [mix,mul_add,sum_add_distrib]

theorem mix_sum (c : ℚ →+* K) (n : ℕ) (h : State) (s : Finset ℕ)
    (F : ℕ → ℕ → ℕ → K) :
    (∑ j ∈ s, mix c n h (F j)) = mix c n h (fun d r => ∑ j ∈ s, F j d r) := by
  unfold mix
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  simp_rw [mul_sum]

theorem mix_congr (c : ℚ →+* K) (n : ℕ) (h : State) {F G : ℕ → ℕ → K}
    (H : ∀ d ∈ Ico 1 n, ∀ r ∈ Ico 1 n, F d r = G d r) :
    mix c n h F = mix c n h G := by
  exact sum_congr rfl fun r hr => sum_congr rfl fun d hd => by rw [H d hd r hr]

theorem mix_marginal (c : ℚ →+* K) (n : ℕ) (h : State) (F : ℕ → K) :
    mix c n h (fun _ r => F r) = ∑ r ∈ Ico 1 n, c (chance n h r) * F r := by
  simp only [mix,chance,map_sum,sum_mul]

end
end Clusteron
