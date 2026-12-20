import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace Curved
noncomputable section

def band (b x : ℕ) := if x % (2*b) < b then 0 else 1

def mask (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, x => band b x + 2*mask b d (x/(2*b))

def energy (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, x => (x%(2*b))^2 + energy b d (x/(2*b))

def color (b d x : ℕ) := mask b d x + 2^d*energy b d x

theorem bits (b d x : ℕ) : mask b d x < 2^d := by
  induction d generalizing x with
  | zero => simp [mask]
  | succ d ih =>
    rw [mask,pow_succ]
    specialize ih (x/(2*b))
    unfold band
    split <;> omega

theorem size (b d x : ℕ) (hb : 0 < b) : energy b d x ≤ d*(2*b)^2 := by
  induction d generalizing x with
  | zero => simp [energy]
  | succ d ih =>
    have h := Nat.mod_lt x (show 0<2*b by omega)
    rw [energy,Nat.succ_mul d,add_comm _ ((2*b)^2)]
    exact Nat.add_le_add (Nat.pow_le_pow_left h.le 2) (ih _)

theorem same {b d x y : ℕ} (h : color b d x = color b d y) :
    mask b d x = mask b d y ∧ energy b d x = energy b d y := by
  unfold color at h
  have m := congrArg (· % (2^d)) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bits _ _ _)] at m
  rw [m] at h
  exact ⟨m,Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel h)⟩

theorem peel {b d x y : ℕ} (h : mask b (d+1) x = mask b (d+1) y) :
    band b x = band b y ∧ mask b d (x/(2*b)) = mask b d (y/(2*b)) := by
  simp only [mask,band] at *
  split_ifs at * <;> omega

end
end Curved
