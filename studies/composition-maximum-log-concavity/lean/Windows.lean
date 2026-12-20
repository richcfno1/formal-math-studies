import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Forall2
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace FixedParts

open Finset

def window (u : ℕ) (f : ℤ → ℕ) (x : ℤ) : ℕ :=
  ∑ i ∈ range u, f (x-1-i)

def Compare (f g : ℤ → ℕ) : Prop :=
  ∀ (x y d : ℤ), y ≤ x → 0 ≤ d → f (x+d) * g y ≤ f x * g (y+d)

theorem window_shift (u : ℕ) (f : ℤ → ℕ) (x c : ℤ) :
    window u f (x+c) = ∑ i ∈ Ico (x-u) x, f (i+c) := by
  unfold window
  refine sum_bij' (fun i _ => x-1-i) (fun i _ => (x-1-i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Ico]
    omega
  · intro i hi
    rw [mem_Ico] at hi
    rw [mem_range]
    omega
  · intro i _
    omega
  · intro i hi
    rw [mem_Ico] at hi
    omega
  · intro i _
    congr 1
    omega

theorem window_forward (u : ℕ) (f : ℤ → ℕ) (x : ℤ) :
    window u f x = ∑ i ∈ range u, f (x-1-u+(i:ℤ)+1) := by
  unfold window
  refine sum_bij' (fun i _ => u-1-i) (fun i _ => u-1-i) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> rw [mem_range] at hi
  · rw [mem_range]; omega
  · rw [mem_range]; omega
  · omega
  · omega
  · congr 1; omega

theorem across {f g : ℤ → ℕ} {A B : Finset ℤ}
    (h : ∀ x ∈ A, ∀ y ∈ B, f y * g x ≤ f x * g y) :
    (∑ y ∈ B, f y) * (∑ x ∈ A, g x) ≤ (∑ x ∈ A, f x) * (∑ y ∈ B, g y) := by
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro x hx
  rw [sum_mul,mul_sum]
  exact sum_le_sum (h x hx)

theorem intervals {f g : ℤ → ℕ} (h : ∀ x y, x ≤ y → f y * g x ≤ f x * g y)
    {a b c d : ℤ} (h1 : a ≤ c) (h2 : b ≤ d) :
    (∑ y ∈ Ico c d, f y) * (∑ x ∈ Ico a b, g x) ≤
      (∑ x ∈ Ico a b, f x) * (∑ y ∈ Ico c d, g y) := by
  let A := Ico a b
  let B := Ico c d
  let C := A ∩ B
  have subA : C ⊆ A := inter_subset_left
  have subB : C ⊆ B := inter_subset_right
  have left : (∑ y ∈ B, f y) * (∑ x ∈ A \ C, g x) ≤
      (∑ x ∈ A \ C, f x) * (∑ y ∈ B, g y) := by
    apply across
    intro x hx y hy
    simp only [C,A,B,mem_sdiff,mem_inter,mem_Ico] at hx hy
    exact h x y (by omega)
  have right : (∑ y ∈ B \ C, f y) * (∑ x ∈ C, g x) ≤
      (∑ x ∈ C, f x) * (∑ y ∈ B \ C, g y) := by
    apply across
    intro x hx y hy
    simp only [C,A,B,mem_sdiff,mem_inter,mem_Ico] at hx hy
    exact h x y (by omega)
  have aux : (∑ y ∈ B, f y) * (∑ x ∈ C, g x) ≤
      (∑ x ∈ C, f x) * (∑ y ∈ B, g y) := by
    rw [← sum_sdiff subB, ← sum_sdiff (f:=g) subB, add_mul,mul_add]
    exact Nat.add_le_add_right right _
  rw [← sum_sdiff (f:=g) subA, ← sum_sdiff (f:=f) subA, mul_add, add_mul]
  exact Nat.add_le_add left aux

theorem Compare.same {f g : ℤ → ℕ} (h : Compare f g) (u : ℕ) :
    Compare (window u f) (window u g) := by
  intro x y d hxy hd
  have h' (i j : ℤ) (hij : i ≤ j) : f (j+(x-y)) * g i ≤ f (i+(x-y)) * g j := by
    simpa only [show i+(x-y)+(j-i)=j+(x-y) by omega, show i+(j-i)=j by omega]
      using h (i+(x-y)) i (j-i) (by omega) (by omega)
  have r := intervals (f:=fun i => f (i+(x-y))) (g:=g) h'
    (show y-u ≤ y+d-u by omega) (show y ≤ y+d by omega)
  have hf (t : ℤ) : window u f (x+t) = ∑ i ∈ Ico (y+t-u) (y+t), f (i+(x-y)) := by
    rw [show x+t=y+t+(x-y) by omega,window_shift]
  have hg (t : ℤ) : window u g t = ∑ i ∈ Ico (t-u) t, g i := by
    simpa using window_shift u g t 0
  rw [hf, show window u f x = _ by simpa using hf 0, hg, hg]
  exact r

end FixedParts
