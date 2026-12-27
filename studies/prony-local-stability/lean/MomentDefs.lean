import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Truncated moment vectors are functions. Only their first `2*n` entries are observed. -/
noncomputable section
namespace Prony

def form {n : ℕ} (m : ℕ → ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * v j * m (i.val + j.val)

def PD (n : ℕ) (m : ℕ → ℝ) : Prop :=
  ∀ v : Fin n → ℝ, v ≠ 0 → 0 < form m v

def lower (L : ℝ) (m : ℕ → ℝ) (k : ℕ) : ℝ := m (k+1) - L * m k

def upper (U : ℝ) (m : ℕ → ℝ) (k : ℕ) : ℝ := U * m k - m (k+1)

def Alt (n : ℕ) (m p : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, k < 2*n → (-1 : ℝ)^k * p k ≤ (-1 : ℝ)^k * m k

structure Rule {n : ℕ} (L U : ℝ) (m : ℕ → ℝ) (x a : Fin n → ℝ) : Prop where
  mono : StrictMono x
  left : ∀ i, L < x i
  right : ∀ i, x i < U
  mass : ∀ i, 0 < a i
  exactness : ∀ k : ℕ, k < 2*n → m k = ∑ i, a i * x i ^ k

end Prony
