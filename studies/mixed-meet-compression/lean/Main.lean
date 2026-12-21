import Recovery
import Powers
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! # Testing the compressed lower bound against the random-family inequality -/

namespace Orient
open Finset

/-- Half diagonal and half cross, after averaging the two ordered
off-diagonal draws of an equal mixture. -/
noncomputable def pairScore (m t : ℕ) : ℝ :=
  (Real.log m + Real.log t) / 2

/-- Twice the common mean frequency 2/3, times log family size. -/
noncomputable def target (m : ℕ) : ℝ :=
  2 * (2 / 3 : ℝ) * Real.log m

theorem pair_compare (m t : ℕ) (hm : 0 < m) (ht : 0 < t) :
    6 * (pairScore m t - target m) =
      Real.log (((m:ℝ) * t)^3) - Real.log ((m:ℝ)^8) := by
  rw [Real.log_pow,Real.log_pow,Real.log_mul (by positivity) (by positivity)]
  unfold pairScore target
  push_cast
  ring

theorem power_compare (r : ℕ) (hr : 0 < r) :
    pairScore (3^r) (6^r) < target (3^r) ∧ target (3^r) < pairScore (3^r) (7^r) := by
  have small : ((3^r * 6^r)^3 : ℕ) < (3^r)^8 := by
    rw [← Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm r 3,Nat.mul_comm r 8,
      Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have large : ((3^r)^8 : ℕ) < (3^r * 7^r)^3 := by
    rw [← Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm r 3,Nat.mul_comm r 8,
      Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  constructor
  · have h : Real.log (((↑(3^r:ℕ):ℝ) * (↑(6^r:ℕ):ℝ))^3) < Real.log ((↑(3^r:ℕ):ℝ)^8) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast small)
    linarith [pair_compare (3^r) (6^r) (by positivity) (by positivity)]
  · have h : Real.log ((↑(3^r:ℕ):ℝ)^8) < Real.log (((↑(3^r:ℕ):ℝ) * (↑(7^r:ℕ):ℝ))^3) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast large)
    linarith [pair_compare (3^r) (7^r) (by positivity) (by positivity)]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem diagonal {D : Family I} (hc : Closed D) :
    product (fun _ : Bool => D) = D := by
  ext z
  rw [product_bool, mem_image]
  constructor
  · rintro ⟨⟨x,y⟩,hm,rfl⟩
    exact hc _ (Finset.mem_product.mp hm).1 _ (Finset.mem_product.mp hm).2
  · intro hz
    exact ⟨(z,z),Finset.mem_product.mpr ⟨hz,hz⟩,inter_self z⟩

theorem Gap.separates {r : ℕ} {F : Bool → Family I} (h : Gap r F) (hr : 0 < r) :
    (∀ j, (product (fun _ : Bool => F j)).card = 3^r) ∧
    pairScore (3^r) (6^r) < target (3^r) ∧
    target (3^r) < pairScore (3^r) (product F).card := by
  rw [h.distinct]
  exact ⟨fun j => by rw [diagonal (h.closed j),h.size],power_compare r hr⟩

end Orient
