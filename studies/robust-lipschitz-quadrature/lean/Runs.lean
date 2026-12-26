import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Backward and forward lengths to a surviving sample on a cyclic mesh. -/
open Finset
noncomputable section
namespace Robust
variable {n : ℕ} [NeZero n] {D : Finset (ZMod n)} {g : ZMod n → ℝ} {i : ZMod n}

def Mesh (g : ZMod n → ℝ) : Prop := (∀ i, 0 ≤ g i) ∧ ∑ i, g i = 1

theorem sum_shift (f : ZMod n → ℝ) (v : ZMod n) :
    ∑ i, f (i + v) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.addRight v) _ _ fun _ => rfl

theorem proper {d : ℕ} (hd : d < n) (hc : D.card ≤ d) : D ≠ univ := by
  intro h
  rw [h, card_univ, ZMod.card] at hc
  omega

theorem back_exists (hD : D ≠ univ) (i : ZMod n) : ∃ k : ℕ, i - k ∉ D := by
  obtain ⟨j,_,hj⟩ := exists_of_ssubset (ssubset_univ_iff.mpr hD)
  exact ⟨(i-j).val, by rwa [ZMod.natCast_zmod_val, sub_sub_cancel]⟩

def age (D : Finset (ZMod n)) (i : ZMod n) : ℕ :=
  if hD : D ≠ univ then Nat.find (back_exists hD i) else 0

theorem age_zero (hi : i ∉ D) : age D i = 0 := by
  have hD : D ≠ univ := by rintro rfl; exact hi (mem_univ _)
  simp only [age, dite_eq_left hD, Nat.find_eq_iff, Nat.cast_zero, sub_zero]
  exact ⟨hi, fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem age_step (hD : D ≠ univ) (hi : i+1 ∈ D) : age D (i+1) = age D i + 1 := by
  rw [age, dite_eq_left hD, age, dite_eq_left hD, Nat.find_eq_iff]
  constructor
  · rw [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
    exact Nat.find_spec (back_exists hD i)
  · rintro (_ | k) hk
    · simpa using hi
    rw [Nat.cast_succ, add_sub_add_right_eq_sub]
    exact Nat.find_min (back_exists hD i) (Nat.lt_of_succ_lt_succ hk)

def past (g : ZMod n → ℝ) (D : Finset (ZMod n)) (i : ZMod n) : ℝ :=
  ∑ j ∈ range (age D i), g (i - (j+1 : ℕ))

theorem past_zero (g : ZMod n → ℝ) (hi : i ∉ D) : past g D i = 0 := by
  simp [past, age_zero hi]

theorem past_step (g : ZMod n → ℝ) (hD : D ≠ univ) (hi : i+1 ∈ D) :
    past g D (i+1) = past g D i + g i := by
  simp only [past, age_step hD hi, sum_range_succ', Nat.cast_succ, add_sub_add_right_eq_sub,
    Nat.cast_zero, sub_zero]

theorem past_nonneg (hg : Mesh g) (D : Finset (ZMod n)) (i : ZMod n) :
    0 ≤ past g D i := sum_nonneg fun _ _ => hg.1 _

def reverseSet (D : Finset (ZMod n)) := univ.filter fun i : ZMod n => -i ∈ D

def reverseMesh (g : ZMod n → ℝ) (i : ZMod n) := g (-i-1)

def future (g : ZMod n → ℝ) (D : Finset (ZMod n)) (i : ZMod n) :=
  past (reverseMesh g) (reverseSet D) (-i)

theorem reverse_proper (hD : D ≠ univ) : reverseSet D ≠ univ := by
  intro he
  apply hD
  refine eq_univ_of_forall fun x => ?_
  have h : -x ∈ reverseSet D := he.symm ▸ mem_univ _
  simpa [reverseSet] using h

theorem future_zero (g : ZMod n → ℝ) (hi : i ∉ D) : future g D i = 0 :=
  past_zero _ (by simpa [reverseSet] using hi)

theorem future_step (g : ZMod n → ℝ) (hD : D ≠ univ) (hi : i ∈ D) :
    future g D i = future g D (i+1) + g i := by
  have he : -(i+1)+1 = -i := by ring
  have h := past_step (reverseMesh g) (reverse_proper hD)
    (i := -(i+1)) (by rw [he]; simpa [reverseSet] using hi)
  rw [he, show reverseMesh g (-(i+1)) = g i by simp [reverseMesh]] at h
  exact h

theorem future_nonneg (hg : Mesh g) (D : Finset (ZMod n)) (i : ZMod n) :
    0 ≤ future g D i := by
  unfold future past reverseMesh
  exact sum_nonneg fun _ _ => hg.1 _

def loss (g : ZMod n → ℝ) (D : Finset (ZMod n)) :=
  ∑ i, (g i ^ 2 + 2 * g i * past g D i)

end Robust
