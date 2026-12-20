import Windows

namespace FixedParts

open Finset

theorem Compare.extend {f g : ℤ → ℕ} (h : Compare f g) {u v : ℕ} (hu : u ≤ v) :
    Compare (window u f) (window v g) := by
  intro x y d hxy hd
  have same := h.same u x y d hxy hd
  have inc : range u ⊆ range v := range_mono hu
  have w (i : ℕ) (hi : i ∈ range v \ range u) :
      window u f (x+d) * g (y-1-i) ≤ window u f x * g (y+d-1-i) := by
    unfold window
    rw [sum_mul,sum_mul]
    apply sum_le_sum
    intro j hj
    simp only [mem_sdiff,mem_range] at hi hj
    rw [show x+d-1-j=x-1-j+d by omega, show y+d-1-i=y-1-i+d by omega]
    exact h _ _ _ (by omega) hd
  have r := sum_le_sum w
  rw [← mul_sum, ← mul_sum] at r
  unfold window at same ⊢
  rw [← sum_sdiff (f:=fun i : ℕ => g (y-1-i)) inc, ← sum_sdiff (f:=fun i : ℕ => g (y+d-1-i)) inc,
    mul_add,mul_add]
  exact Nat.add_le_add r same

/-- W counts ordered positive parts with separate upper bounds in A. -/
def W : List ℕ → ℤ → ℕ
  | [], x => if x=0 then 1 else 0
  | u::A, x => window u (W A) x

abbrev Bounds := List.Forall₂ (α:=ℕ) (β:=ℕ) (· ≤ ·)

theorem compare_counts {A B : List ℕ} (h : Bounds A B) : Compare (W A) (W B) := by
  induction h with
  | nil =>
    intro x y d hxy hd
    simp only [W]
    split_ifs <;> omega
  | cons hu _ ih =>
    intro x y d hxy hd
    simp only [W]
    exact ih.extend hu x y d hxy hd

theorem counts_mono {A B : List ℕ} (h : Bounds A B) (x : ℤ) : W A x ≤ W B x := by
  induction h generalizing x with
  | nil => exact le_rfl
  | cons hu _ ih =>
    rw [W,W]
    unfold window
    exact (sum_le_sum (fun i _ => ih _)).trans (sum_le_sum_of_subset (range_mono hu))

theorem counts_neg {x : ℤ} (hx : x < 0) (A : List ℕ) : W A x = 0 := by
  induction A generalizing x with
  | nil => simp [W, ne_of_lt hx]
  | cons u A ih =>
    rw [W,window]
    exact sum_eq_zero fun i _ => ih (by omega)

theorem exchange (A : List ℕ) (u v : ℕ) (x : ℤ) :
    W (u::v::A) x = W (v::u::A) x := by
  simp only [W,window]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  omega

theorem counts_perm {A B : List ℕ} (p : A.Perm B) (x : ℤ) : W A x = W B x := by
  induction p generalizing x with
  | nil => rfl
  | cons u _ ih =>
    rw [W,W]
    unfold window
    exact sum_congr rfl fun i _ => ih _
  | swap u v A => exact exchange A v u x
  | trans _ _ ih jh => exact (ih x).trans (jh x)

theorem raise_cap (A : List ℕ) (u : ℕ) (x : ℤ) :
    W ((u+1)::A) x = W (u::A) x + W A (x-1-u) := by
  rw [W, W]
  unfold window
  rw [sum_range_succ]

theorem compare_raise {A B : List ℕ} (h : Bounds A B) {u v : ℕ} (hu : u ≤ v)
    {x y : ℤ} (hxy : y ≤ x) :
    W (u::A) x * W ((v+1)::B) y ≤ W ((u+1)::A) x * W (v::B) y := by
  rw [raise_cap,raise_cap,mul_add,add_mul]
  apply Nat.add_le_add_left
  rw [W,W, window_forward, window_forward]
  rw [sum_mul,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset (range_mono hu))
  apply sum_le_sum
  intro i _
  rw [add_assoc, add_assoc (y-1-v)]
  exact compare_counts h _ _ _ (by omega) (by omega)

end FixedParts
