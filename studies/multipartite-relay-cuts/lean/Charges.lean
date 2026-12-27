import Escape

noncomputable section
namespace Relay
open Finset

open scoped Classical
variable {I V : Type} [Fintype V] (G : Fabric I V) {Q : Quota I}
variable {d : Demand V} {f : Flow V}

def spent (f : Flow V) (i j : I) :=
  ∑ a ∈ sites G i, ∑ b, ∑ u ∈ sites G i, ∑ v ∈ sites G j,
    if j = i then 0 else f a b u v + f a b v u

theorem spent_pos (h : Routes G Q d f) (i j : I) : 0 ≤ spent G f i j := by
  apply sum_nonneg
  intro a _
  apply sum_nonneg
  intro b _
  apply sum_nonneg
  intro u _
  apply sum_nonneg
  intro v _
  split
  · exact le_rfl
  · exact add_nonneg (h.positive _ _ _ _) (h.positive _ _ _ _)

theorem covered [Fintype I] (hd : Admissible G d) (h : Routes G Q d f) (i : I) :
    target G i ≤ ∑ j, spent G f i j := by
  rw [demand_sum G hd]
  unfold spent
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro a ha
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [sum_comm]
  have e := escape G hd h a b
  rw [(mem_sites G i a).mp ha] at e
  apply e.trans
  apply sum_le_sum
  intro u _
  rw [group_sum G]

theorem spent_eq {i j : I} (hij : i ≠ j) :
    spent G f i j = ∑ u ∈ sites G i, ∑ v ∈ sites G j, ∑ a ∈ sites G i, incident f a u v := by
  simp only [spent,incident,hij.symm,↓reduceIte]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext b
    rw [sum_comm]
    arg 2
    ext u
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]

theorem charge (h : Routes G Q d f) {i j : I} (hij : i ≠ j) (u v : V) :
    (∑ a ∈ sites G i, incident f a u v) + (∑ a ∈ sites G j, incident f a v u) ≤
    load f u v := by
  have dis : Disjoint (sites G i) (sites G j) := by
    rw [disjoint_left]
    intro a ha hb
    exact hij (((mem_sites _ _ _).mp ha).symm.trans ((mem_sites _ _ _).mp hb))
  have e (a : V) : incident f a v u = incident f a u v := by
    unfold incident
    apply sum_congr rfl
    intro b _
    exact add_comm _ _
  simp_rw [e]
  rw [← sum_union dis]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro a _ _
  exact sum_nonneg fun b _ => add_nonneg (h.positive _ _ _ _) (h.positive _ _ _ _)

def total (f : Flow V) (i j : I) := ∑ u ∈ sites G i, ∑ v ∈ sites G j, load f u v

theorem charges (h : Routes G Q d f) {i j : I} (hij : i ≠ j) :
    spent G f i j + spent G f j i ≤ total G f i j := by
  rw [spent_eq G hij,spent_eq G hij.symm]
  rw [sum_comm (s := sites G j) (t := sites G i),← sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [← sum_add_distrib]
  exact sum_le_sum fun v _ => charge G h hij u v

theorem total_le (h : Routes G Q d f) {i j : I} (hij : i ≠ j) :
    total G f i j ≤ budget G Q i j := by
  rw [budget,mass,mass,mul_sum (s := sites G i),sum_mul]
  apply sum_le_sum
  intro u hu
  rw [mul_sum]
  apply sum_le_sum
  intro v hv
  have eu := (mem_sites G i u).mp hu
  have ev := (mem_sites G j v).mp hv
  simpa only [eu,ev] using h.capacity u v (fun he => hij (eu.symm.trans (he.trans ev)))

theorem charge_shares [Fintype I] (hd : Admissible G d) (h : Routes G Q d f) :
    Shares (target G) (budget G Q) (spent G f) := by
  refine ⟨spent_pos G h,?_,covered G hd h⟩
  intro i j
  by_cases e : i = j
  · subst j
    simp [spent,budget_diag]
  exact (charges G h e).trans (total_le G h e)

end Relay
