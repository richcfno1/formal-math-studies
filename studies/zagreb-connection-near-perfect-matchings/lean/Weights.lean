import Bipart

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Zagreb
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable [DecidableEq V] [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

variable {A B : Finset V}

theorem sum_neigh (ht : cut G A B) {x : V} (a : x ∈ A) (f : V → ℕ) :
    (∑ y ∈ G.neighborFinset x, f y) = ∑ y ∈ B, if G.Adj x y then f y else 0 := by
  have eq : G.neighborFinset x = {y ∈ B | G.Adj x y} := by
    ext y
    rw [mem_filter, mem_neighborFinset]
    exact ⟨fun e => ⟨ht.1.mem_of_mem_adj a e,e⟩, And.right⟩
  rw [eq,sum_filter]

theorem reflect (ht : cut G A B) (f g : V → ℕ) :
    (∑ x ∈ A, f x * ∑ y ∈ G.neighborFinset x, g y) =
    ∑ y ∈ B, g y * ∑ x ∈ G.neighborFinset y, f x := by
  have swap (x : V) (a : x ∈ A) :
      f x * (∑ y ∈ G.neighborFinset x, g y) =
      ∑ y ∈ B, g y * (if G.Adj y x then f x else 0) := by
    rw [sum_neigh ht a, mul_sum]
    apply sum_congr rfl
    intro y _
    by_cases e : G.Adj x y
    · simp [e,e.symm,mul_comm]
    · simp [e,show ¬ G.Adj y x from fun r => e r.symm]
  rw [sum_congr rfl swap,sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [sum_neigh (cut_swap ht) hy,mul_sum]

theorem half (ht : cut G A B) :
    ZC2 G = ∑ x ∈ A, conn G x * ∑ y ∈ G.neighborFinset x, conn G y := by
  unfold ZC2
  simp_rw [← mul_sum]
  rw [← ht.2, sum_union (cut_disjoint ht), ← reflect ht (conn G) (conn G)]
  omega

theorem three_kernel (ht : cut G A B) {x : V} (hx : x ∈ A) (f : V → ℕ) :
    (∑ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset y, ∑ w ∈ G.neighborFinset z, f w) =
      ∑ w ∈ B, f w * walks3 G x w := by
  have step (y : V) (hy : y ∈ G.neighborFinset x) :
      (∑ z ∈ G.neighborFinset y, ∑ w ∈ G.neighborFinset z, f w) =
      ∑ w ∈ B, f w * (∑ z ∈ G.neighborFinset w, if G.Adj y z then 1 else 0) := by
    have yb := isBipartiteWith_neighborFinset_subset ht.1 hx hy
    have eq := reflect ht (fun z => if G.Adj y z then 1 else 0) f
    rw [sum_neigh (cut_swap ht) yb]
    simpa [ite_mul] using eq
  rw [sum_congr rfl step,sum_comm]
  simp_rw [walks3, mul_sum]

theorem triple_sum (h : G.IsTree) (ht : cut G A B) :
    ZC2 G = ∑ x ∈ A, ∑ w ∈ B, excess G x * excess G w * walks3 G x w := by
  rw [half (cut_swap ht)]
  have eq := reflect (cut_swap ht) (fun y => ∑ z ∈ G.neighborFinset y, conn G z) (excess G)
  have step (x : V) (_ : x ∈ B) :
      conn G x * (∑ z ∈ G.neighborFinset x, conn G z) =
       (∑ z ∈ G.neighborFinset x, conn G z) * ∑ w ∈ G.neighborFinset x, excess G w := by
    rw [conn_sum h x,mul_comm]
  rw [sum_congr rfl step,eq]
  apply sum_congr rfl
  intro x hx
  simp_rw [conn_sum h]
  rw [three_kernel ht hx,mul_sum]
  simp_rw [mul_assoc]

def squares (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : ℕ :=
  ∑ x ∈ A, excess G x ^ 2

theorem weight_identity (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (∑ x ∈ A, ∑ w ∈ B, excess G x * excess G w * (1 + excess G x + excess G w)) =
      (∑ x ∈ A, excess G x) * (∑ w ∈ B, excess G w) +
      squares G A * (∑ w ∈ B, excess G w) + (∑ x ∈ A, excess G x) * squares G B := by
  unfold squares
  simp_rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp_rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  ring

theorem moment_bound (h : G.IsTree) (ht : cut G A B) :
    ZC2 G ≤ (∑ x ∈ A, excess G x) * (∑ w ∈ B, excess G w) +
      squares G A * (∑ w ∈ B, excess G w) + (∑ x ∈ A, excess G x) * squares G B := by
  rw [triple_sum h ht, ← weight_identity]
  refine sum_le_sum fun x hx => sum_le_sum fun w hw => Nat.mul_le_mul_left _ (walks_le h ?_)
  exact fun e => disjoint_left.mp (cut_disjoint ht) hx (e.symm ▸ hw)

end Zagreb
