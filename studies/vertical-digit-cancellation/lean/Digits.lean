import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.SetTheory.Cardinal.Finite

namespace Vertical

def Digits (n N : ℕ) : Prop := 10^n ≤ 10*N ∧ N < 10^n

def Mark (h n N D k : ℕ) : Prop :=
  Digits n N ∧ Digits n D ∧ D < N ∧ k < n ∧
    ∃ a b c d : ℕ, b < 10^k ∧ d < 10^k ∧
    N = (10*a+h)*10^k + b ∧ D = (10*c+h)*10^k + d ∧
    0 < c*10^k+d ∧ N*(c*10^k+d) = D*(a*10^k+b)

abbrev Triple := ℕ × ℕ × ℕ
def Samples (h n : ℕ) := {s : Triple // Mark h n s.1 s.2.1 s.2.2}

def Multiple (h n : ℕ) := {s : Samples h n //
  ∃ j, j ≠ s.val.2.2 ∧ Mark h n s.val.1 s.val.2.1 j}

noncomputable def C (h n : ℕ) := Nat.card (Samples h n)
noncomputable def R (h n : ℕ) := Nat.card (Multiple h n)

namespace Digits

theorem pos {n N : ℕ} (h : Digits n N) : 0 < N := by
  have := h.1
  have : 0 < (10:ℕ)^n := by positivity
  omega

theorem shorten {n N A b k : ℕ} (h : Digits n N) (hk : k < n)
    (hb : b < 10^k) (e : N = A*10^k+b) : Digits (n-k) A := by
  unfold Digits at h
  have eq := Nat.pow_sub_mul_pow 10 hk.le
  rw [← eq,e] at h
  constructor
  · by_contra! hl
    have div : 10 ∣ 10^(n-k) := by
      exact dvd_pow_self _ (by omega)
    obtain ⟨u,u0⟩ := div
    have step' := Nat.mul_le_mul_right (10^k) (show A+1 ≤ u by omega)
    rw [u0] at h
    nlinarith [h.1]
  · by_contra! hl
    exact (not_lt.mpr (Nat.le_add_right _ b)) (h.2.trans_le (Nat.mul_le_mul_right _ hl))

theorem lengthen {n A b k : ℕ} (h : Digits n A) (hb : b < 10^k) :
    Digits (n+k) (A*10^k+b) := by
  rw [Digits,pow_add]
  constructor
  · nlinarith [Nat.mul_le_mul_right (10^k) h.1]
  · nlinarith [Nat.mul_le_mul_right (10^k) (show A+1 ≤ 10^n from h.2)]

end Digits

theorem split_unique {B A b A' b' : ℕ} (hb : b < B) (hb' : b' < B)
    (e : A*B+b=A'*B+b') : A=A' ∧ b=b' := by
  have q : A=A' := by
    rcases lt_trichotomy A A' with h|h|h
    · nlinarith [Nat.mul_le_mul_right B (show A+1 ≤ A' from h)]
    · exact h
    · nlinarith [Nat.mul_le_mul_right B (show A'+1 ≤ A from h)]
  subst A'
  exact ⟨rfl,by omega⟩

namespace Samples

def coordinates {h n : ℕ} (s : Samples h n) : Fin (10^n) × Fin (10^n) × Fin n :=
  (⟨s.val.1,s.property.1.2⟩,⟨s.val.2.1,s.property.2.1.2⟩,⟨s.val.2.2,s.property.2.2.2.1⟩)

theorem coordinates_inj {h n : ℕ} : Function.Injective (@coordinates h n) := by
  rintro ⟨⟨N,D,k⟩,m⟩ ⟨⟨N',D',k'⟩,m'⟩ eq
  apply Subtype.ext
  simpa [coordinates] using eq

instance {h n : ℕ} : Finite (Samples h n) := Finite.of_injective _ coordinates_inj

end Samples

instance {h n : ℕ} : Finite (Multiple h n) := by unfold Multiple; infer_instance

theorem crude (h n : ℕ) : C h n ≤ 10^n*(10^n*n) := by
  simpa [C,Nat.card_prod,Nat.card_fin] using
    (Nat.card_le_card_of_injective _ (@Samples.coordinates_inj h n))

end Vertical
