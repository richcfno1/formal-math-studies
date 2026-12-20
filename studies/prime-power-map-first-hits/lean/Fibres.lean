import Step
import Conjecture

noncomputable section
open Filter
namespace PrimeMap

def R (w : ℕ) := 2 * U (D 2 w)
def frequency (w n : ℕ) : ℝ := (G w n:ℝ)/n

variable {w n j : ℕ}

theorem R_pos (w : ℕ) : 0 < R w := by unfold R U; positivity

theorem stage (hw : landmark w) (j : ℕ) :
    ∀ n, w ≤ n → n ≤ U (D (2^(j+1)) w) → (2^j+1)*n ≤ 2^j*R w*G w n := by
  induction j with
  | zero =>
    intro n l u
    rw [pow_zero,one_mul,show (1:ℕ)+1=2 by rfl]
    rw [pow_one] at u
    exact (Nat.mul_le_mul_left 2 u).trans (Nat.le_mul_of_pos_right _ (G_pos hw l))
  | succ j ih =>
    intro n l u
    rw [pow_succ' _ (j+1),D_double] at u
    apply (propagate (k:=2^(j+1)) (B:=w) (by positivity) rfl _ u).2 l
    intro i a b
    rw [pow_succ']
    linarith only [ih _ a b]

theorem fibre_bound (hw : landmark w) (h : w ≤ n) : n ≤ R w * G w n := by
  have e : n ≤ U (D (2^(n+1)) w) := by
    have u := D_size (show 0 < (2:ℕ)^(n+1) by positivity) w
    have := Nat.lt_two_pow_self (n:=n+1)
    exact le_trans (by omega) (upow _)
  have u := stage hw n n h e
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^n by positivity)
  linarith only [u,Nat.zero_le n]

theorem frequency_lower (hw : landmark w) (h : w ≤ n) :
    (1:ℝ)/R w ≤ frequency w n := by
  have u : 0 < n := lt_of_lt_of_le (hw.elim (fun e => by omega) IsPrimePow.pos) h
  have v := R_pos w
  rw [frequency,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (G w n:ℝ)]
  exact_mod_cast fibre_bound hw h

theorem support (w : ℕ) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ frequency w n) ↔ landmark w := by
  constructor
  · rintro ⟨c,h,u⟩
    obtain ⟨n,hn⟩ := u.exists
    by_contra a
    have e : G w n = 0 := by
      unfold G H
      rw [count_sum]
      apply Finset.sum_eq_zero
      intro i hi
      refine ite_eq_right (fun z => a ?_)
      exact z ▸ W_landmark (show 0 < i from (Finset.mem_Ico.mp hi).1)
    rw [frequency,e,Nat.cast_zero,zero_div] at hn
    exact h.not_ge hn
  have p := R_pos w
  exact fun h => ⟨1/R w,by positivity,
    (eventually_ge_atTop w).mono (fun _ => frequency_lower h)⟩

theorem density_upper (hn : 0 < n) : density n ≤ 1 - (1:ℝ)/R 1 := by
  have t := frequency_lower (w:=1) (.inl rfl) hn
  have e : density n + frequency 1 n = 1 := by
    rw [density,frequency,← add_div,← Nat.cast_add,complement,div_self (by positivity)]
  linarith

end PrimeMap
