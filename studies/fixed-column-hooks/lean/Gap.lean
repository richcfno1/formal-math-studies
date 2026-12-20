import Collapse
import EulerTail

noncomputable section
namespace ColumnHooks
open Finset PowerSeries

/-- Residual series past the last zero of the shifted difference. -/
def L (r : ℕ) : ℕ → Series
  | 0 => E (r+1)
  | t+1 => X ^ r * L r t + E (r+1) * P (t+1)

theorem E_step (r : ℕ) : E (r+1) - 1 = X ^ (r+1) * E (r+1) := by
  have h := U_E (show 0 < r+1 by omega)
  rw [U, sub_mul, one_mul, sub_eq_iff_eq_add] at h
  exact sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))

theorem P_step (t : ℕ) : P (t+1) = P t + X ^ (t+1) * P (t+1) := by
  have h := UP t
  rwa [U, sub_mul, one_mul, sub_eq_iff_eq_add] at h

theorem residual (r t : ℕ) :
    E (r+1) * P t - T (r+1) t = X ^ (r+1+t) * L r t := by
  induction t with
  | zero => simp [L,E_step]
  | succ t ih =>
    rw [T_succ]
    calc
      _ = (E (r+1) - 1) * P (t+1) - X ^ (r+1) * T (r+1) t := by ring
      _ = X ^ (r+1) * (E (r+1) * P t - T (r+1) t +
          X ^ (t+1) * E (r+1) * P (t+1)) := by
        rw [E_step]
        conv_lhs => lhs; rhs; rw [P_step]
        ring
      _ = _ := by rw [ih, L]; simp only [pow_add]; ring

theorem L_good (r t : ℕ) : Good (L r t) := by
  induction t with
  | zero => exact E_good _
  | succ t ih =>
    have hf := (E_good (r+1)).full_mul (P_full t)
    suffices Full (L r (t+1)) from this.good
    intro n
    rw [L, map_add, coeff_X_pow_mul']
    exact add_pos_of_nonneg_of_pos (by split; exact ih.nn _; exact le_rfl) (hf _)

theorem tail_full (r t : ℕ) : Full (G t * L r t) := by
  cases t with
  | zero => rw [mul_comm]; exact (L_good _ _).full_mul G_full
  | succ t =>
    apply (G_good _).full_mul
    intro n
    rw [L, map_add, coeff_X_pow_mul']
    exact add_pos_of_nonneg_of_pos (by split; exact (L_good _ _).nn _; exact le_rfl)
      ((E_good _).full_mul (P_full t) _)

def parts (d : ℕ) : Series := X ^ d * E d * G 0
def shifted (d t : ℕ) : Series := X ^ d * G t * T d t
def hooks (d t : ℕ) : Series := X ^ (t+1) * shifted d t

theorem gap_factor (r t : ℕ) :
    parts (r+1) - shifted (r+1) t = X ^ (2*(r+1)+t) * (G t * L r t) := by
  rw [parts, shifted, G_cut t]
  calc
    _ = X ^ (r+1) * G t * (E (r+1) * P t - T (r+1) t) := by ring
    _ = _ := by rw [residual, show 2*(r+1)+t = (r+1)+(r+1+t) by omega, pow_add]; ring

theorem coeff_support {a : Series} (ha : Full a) (s n : ℕ) :
    0 ≤ coeff n (X ^ s * a) ∧ (0 < coeff n (X ^ s * a) ↔ s ≤ n) := by
  rw [coeff_X_pow_mul']
  split
  · exact ⟨(ha _).le, iff_of_true (ha _) (by assumption)⟩
  · simp_all

theorem sharp_stability {d : ℕ} (hd : 1 ≤ d) (t n : ℕ) :
    0 ≤ coeff n (parts d - shifted d t) ∧
      (0 < coeff n (parts d - shifted d t) ↔ 2*d+t ≤ n) := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r+1 := ⟨d-1,by omega⟩
  rw [gap_factor]
  exact coeff_support (tail_full _ _) _ _

end ColumnHooks
