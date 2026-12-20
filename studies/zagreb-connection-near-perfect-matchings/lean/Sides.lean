import Weights

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Zagreb
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable [DecidableEq V] [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

variable {A B : Finset V}

theorem sum_core (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    ∑ x ∈ core G A, excess G x = ∑ x ∈ A, excess G x := by
  apply sum_subset (filter_subset _ _)
  intro x hx h
  simp [hx] at h
  exact h

theorem core_size (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    #(core G A) ≤ ∑ x ∈ A, excess G x := by
  rw [← sum_core, card_eq_sum_ones]
  exact sum_le_sum fun _ ha => (mem_filter.mp ha).2

theorem core_pos (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (hp : 0 < ∑ x ∈ A, excess G x) : 0 < #(core G A) := by
  rw [← sum_core] at hp
  by_contra! hn
  rw [card_eq_zero.mp (by omega : #(core G A) = 0),sum_empty] at hp
  omega

theorem excess_split (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    (∑ x ∈ A, excess G x) =
    #(core G A) + ∑ x ∈ core G A, (excess G x - 1) := by
  rw [← sum_core, card_eq_sum_ones, ← sum_add_distrib]
  exact sum_congr rfl fun _ hx => (Nat.add_sub_of_le (mem_filter.mp hx).2).symm

theorem square_bound (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    {s p u : ℕ} (hs : (∑ x ∈ A, excess G x) = s) (hp : #(core G A) = p + 1)
    (hu : s = p + 1 + u) : squares G A + u * p ≤ s * (u + 1) := by
  have extra : (∑ x ∈ core G A, (excess G x - 1)) = u := by
    have := excess_split G A
    omega
  have sub : squares G A = ∑ x ∈ core G A, excess G x ^ 2 := by
    symm
    apply sum_subset (filter_subset _ _)
    intro x hx h
    simp [hx] at h
    simp [h]
  have est : squares G A ≤ ∑ x ∈ core G A, (excess G x + (excess G x - 1) * (u + 1)) := by
    rw [sub]
    apply sum_le_sum
    intro x hx
    have xpos : 1 ≤ excess G x := (mem_filter.mp hx).2
    have xle : excess G x - 1 ≤ u := by
      rw [← extra]
      exact single_le_sum (f := fun z => excess G z - 1) (fun _ _ => Nat.zero_le _) hx
    have eql : excess G x = excess G x - 1 + 1 := by omega
    nlinarith [Nat.mul_le_mul_left (excess G x - 1) xle]
  rw [sum_add_distrib, sum_core, ← sum_mul, extra, hs] at est
  rw [hu] at est ⊢
  nlinarith

theorem moment_loss (h : G.IsTree) (ht : cut G A B)
    {s t p q u v : ℕ} (hs : (∑ x ∈ A, excess G x) = s)
    (ht' : (∑ x ∈ B, excess G x) = t)
    (hp : #(core G A) = p + 1) (hq : #(core G B) = q + 1)
    (hu : s = p + 1 + u) (hv : t = q + 1 + v) :
    ZC2 G + t * (u * p) + s * (v * q) ≤ s * t * (3 + u + v) := by
  have b := moment_bound h ht
  rw [hs,ht'] at b
  have x := Nat.mul_le_mul_left t (square_bound G A hs hp hu)
  have y := Nat.mul_le_mul_left s (square_bound G B ht' hq hv)
  linarith

end Zagreb
