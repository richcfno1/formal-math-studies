import Paths3

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Zagreb
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable [DecidableEq V] [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

def walks3 (G : SimpleGraph V) [DecidableRel G.Adj] (x w : V) : ℕ :=
  ∑ y ∈ G.neighborFinset x, ∑ z ∈ G.neighborFinset w, if G.Adj y z then 1 else 0

theorem adjacent_walks (h : G.IsTree) {x w : V} (e : G.Adj x w) :
    walks3 G x w = 1 + excess G x + excess G w := by
  have ex : w ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr e
  have ew : x ∈ G.neighborFinset w := (G.mem_neighborFinset _ _).mpr e.symm
  have single (y : V) (hy : y ∈ (G.neighborFinset x).erase w) :
      (∑ z ∈ G.neighborFinset w, if G.Adj y z then 1 else 0) = 1 := by
    obtain ⟨ne,a⟩ := mem_erase.mp hy
    have b := (G.mem_neighborFinset _ _).mp a
    rw [sum_eq_single_of_mem x ew]
    · simp [b.symm]
    intro z hz nz
    exact ite_eq_right fun yz =>
      nz (path2_unique h yz ((G.mem_neighborFinset _ _).mp hz).symm b.symm e ne)
  have whole : (∑ z ∈ G.neighborFinset w, if G.Adj w z then 1 else 0) = G.degree w := by
    rw [← card_neighborFinset_eq_degree, card_eq_sum_ones]
    exact sum_congr rfl fun z hz => ite_eq_left ((G.mem_neighborFinset _ _).mp hz)
  rw [walks3, ← sum_erase_add _ _ ex, sum_congr rfl single, whole, sum_const, smul_eq_mul,
    mul_one, card_erase_of_mem ex, card_neighborFinset_eq_degree]
  have := e.degree_pos_right
  unfold excess
  omega

theorem walks_le (h : G.IsTree) {x w : V} (d : x ≠ w) :
    walks3 G x w ≤ 1 + excess G x + excess G w := by
  by_cases e : G.Adj x w
  · exact (adjacent_walks h e).le
  have eq : walks3 G x w =
      #{p ∈ (G.neighborFinset x ×ˢ G.neighborFinset w) | G.Adj p.1 p.2} := by
    rw [card_eq_sum_ones, sum_filter, sum_product]
    rfl
  rw [eq]
  refine le_trans (b := 1) (card_le_one.mpr ?_) (by omega)
  rintro ⟨y,z⟩ hyz ⟨y',z'⟩ hyz'
  simp only [mem_filter, mem_product, mem_neighborFinset] at hyz hyz'
  exact Prod.ext_iff.mpr (path3_unique h hyz.1.1 hyz.2 hyz.1.2.symm hyz'.1.1
    hyz'.2 hyz'.1.2.symm d e)

end Zagreb
