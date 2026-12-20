import Divide

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y z : V}

def alive (G : SimpleGraph V) (x : V) : ℝ := if 2 ≤ G.degree x then 1 else 0

namespace Rooted

variable (R : Rooted G)

def active := (G.neighborFinset R.root).filter (fun x => 2 ≤ G.degree x)

theorem onActive : x ∈ R.active ↔ G.Adj R.root x ∧ 2 ≤ G.degree x := by simp [active]

theorem climb {x : V} (d : 2 ≤ G.degree x) (n : x ≠ R.root) : R.active.Nonempty := by
  by_cases a : R.par x=R.root
  · exact ⟨x,R.onActive.mpr ⟨by rw [← a]; exact (R.back x n).1.symm,d⟩⟩
  exact climb (R.nextUp n a) a
termination_by G.dist x R.root
decreasing_by have := (R.back x n).2; omega

theorem activePos (h : G.degree R.root+2 ≤ Fintype.card V) : 0 < R.active.card := by
  have t := R.tailCount
  by_contra! z
  have a (x : V) (n : x ∈ R.tail) : (R.kids x).card=0 := by
    have v := (mem_erase.mp n).1
    by_contra b
    have := R.count v
    exact (not_lt.mpr z) (card_pos.mpr (R.climb (by omega : 2 ≤ G.degree x) v))
  rw [sum_eq_zero a] at t
  omega

theorem rootSplit (a : x ∈ R.active) :
    let S := (G.neighborFinset R.root).erase x
    S.card = G.degree R.root-1 ∧
    charge G R.root = sectionSum G R.root S +
      ∑ z ∈ S, w (G.degree R.root) (G.degree x) (G.degree z) := by
  have b := (mem_filter.mp a).1
  exact ⟨by rw [card_erase_of_mem b,card_neighborFinset_eq_degree],
    separate (notMem_erase _ _) (insert_erase b).symm⟩

theorem rootLow (a : 0 < R.active.card) : crown (G.degree R.root) ≤ charge G R.root := by
  obtain ⟨x,h⟩ := card_pos.mp a
  obtain ⟨m,s⟩ := R.rootSplit h
  let S := (G.neighborFinset R.root).erase x
  have p : 1 ≤ G.degree R.root := by
    rw [← card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨x,(mem_filter.mp h).1⟩
  have k (z : V) (j : z ∈ S) : 1 ≤ G.degree z := by
    have := R.count ((mem_neighborFinset _ _ _).mp (mem_of_mem_erase j)).ne.symm
    omega
  unfold crown
  rw [s]
  apply add_le_add
  · rw [← m]
    exact pairLower (erase_subset _ _) k
  have u : (S.card:ℝ) = G.degree R.root-1 := by rw [m,Nat.cast_sub p,Nat.cast_one]
  rw [← u,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun z j => monoW le_rfl (R.onActive.mp h).2 (k z j)

theorem rootSharp (a : R.active.card=1) (clean : ∀ x, x ≠ R.root → G.degree x ≤ 2) :
    charge G R.root = crown (G.degree R.root) := by
  obtain ⟨x,j⟩ := card_eq_one.mp a
  have h : x ∈ R.active := j.symm ▸ mem_singleton_self _
  obtain ⟨m,s⟩ := R.rootSplit h
  obtain ⟨e,c⟩ := R.onActive.mp h
  have r := le_antisymm (clean x e.ne.symm) c
  let S := (G.neighborFinset R.root).erase x
  have k (z : V) (p : z ∈ S) : G.degree z = 1 := by
    have b := (mem_neighborFinset _ _ _).mp (mem_of_mem_erase p)
    have := R.count b.ne.symm
    by_contra y
    have u := R.onActive.mpr ⟨b,by omega⟩
    rw [j,mem_singleton] at u
    exact (mem_erase.mp p).1 u
  have u : (S.card:ℝ) = G.degree R.root-1 := by
    have p : 1 ≤ G.degree R.root := by rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨x,(mem_filter.mp h).1⟩
    rw [m,Nat.cast_sub p,Nat.cast_one]
  unfold crown
  rw [s,pairExact (erase_subset _ _) k,m,r,← u]
  congr 1
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro z p
  rw [k z p]

end Rooted

end
end Spider
