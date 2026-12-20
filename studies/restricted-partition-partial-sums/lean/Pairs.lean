import Fiber
open Finset
namespace PartialSums

variable {m b : ℕ} {i j : Fin m}

def pair (i j : Fin m) (x y : ℕ) : Tuple m :=
  fun k => (if k=i then x else 0) + if k=j then y else 0

theorem pair_sum (h : i ≠ j) (x y : ℕ) (f : Fin m → ℕ → ℕ) (hf : ∀ k, f k 0 = 0) :
    ∑ k, f k (pair i j x y k) = f i x + f j y := by
  have e : ∀ k, f k (pair i j x y k) =
      (if k=i then f i x else 0) + if k=j then f j y else 0 := by
    intro k
    by_cases hi : k=i
    · subst k; simp [pair,h]
    by_cases hj : k=j
    · subst k; simp [pair,h.symm]
    simp [pair,hi,hj,hf]
  simp_rw [e]
  rw [sum_add_distrib]
  simp

theorem pair_clear (h : i ≠ j) (x y : ℕ) :
    Clear b 2 univ (pair i j x y) ↔ ∀ a, digit b x a + digit b y a < 2 := by
  unfold Clear
  apply forall_congr'
  intro a
  have e := pair_sum h x y (fun _ n => digit b n a) (fun _ => atZero _ _)
  rw [e]

theorem pair_rows (h : i ≠ j) {x y : ℕ} (hx : Allowed b 2 x) (hy : Allowed b 2 y) :
    Rows b 2 univ (pair i j x y) := by
  intro k _
  by_cases hi : k=i
  · subst k; simpa [pair,h] using hx
  by_cases hj : k=j
  · subst k; simpa [pair,h.symm] using hy
  intro a
  simp [pair,hi,hj]

theorem twinFails (hb : 2 ≤ b) (h : i ≠ j) :
    ¬Survives b 2 univ (pair i j b b) := by
  intro hz
  have hh := (pair_clear h b b).mp ((criterion hb Nat.prime_two
    (pair_rows h (radix_ok le_rfl hb) (radix_ok le_rfl hb))).mp hz) 1
  have he : digit b b 1 = 1 := by
    rw [tail,Nat.div_self (by omega : 0 < b),units,Nat.mod_eq_of_lt hb]
  omega

theorem squareClear (hb : 2 ≤ b) (h : i ≠ j) : Clear b 2 univ (pair i j (b*b) 1) := by
  rw [pair_clear h]
  rintro (_|a)
  · simp [Nat.mod_eq_of_lt hb]
  · rw [tail,Nat.mul_div_cancel_left _ (by omega : 0 < b),low hb,add_zero]
    exact radix_ok le_rfl hb _

theorem weights (h : i < j) (hb : 2 ≤ b) :
    ∃ V, validV (m:=m) V ∧ V j = b * V i := by
  let c := m + 1
  let V : Tuple m := fun k => if k < j then c+k.val else b*(c+i.val)+(k.val-j.val)
  have hbig : m+c ≤ b*(c+i.val) := by
    have := Nat.mul_le_mul_right (c+i.val) hb
    unfold c at *
    omega
  refine ⟨V,⟨?_,?_⟩,?_⟩
  · intro k
    unfold V c
    unfold c at hbig
    split <;> omega
  · intro x y hxy
    unfold V
    split <;> split <;> omega
  · simp [V,h]

end PartialSums
