import Propagation

namespace Balance

open Finset
open scoped Classical
noncomputable section

namespace Sticks

variable {d : ℕ} {w : Word d} {e : ℕ → ℕ} (s : Sticks w e)
include s

theorem start : ∃ i, 2 ≤ i ∧ e i = d+1 ∧ e (i+1) = d-1 := by
  have h : e 2 = d+1 ∨ e 3 = d+1 ∨ e 4 = d+1 := by
    have := s.gaps 3
    have u : e 3 = d → e 4 = d+1 := s.right
    have l : e 2 = d+1 ↔ e 3 = d-1 := s.cross 2
    omega
  obtain ⟨i,hi,u⟩ : ∃ i, 2 ≤ i ∧ e i = d+1 := by
    rcases h with f|f|f
    · exact ⟨2,le_rfl,f⟩
    · exact ⟨3,by omega,f⟩
    · exact ⟨4,by omega,f⟩
  exact ⟨i,hi,u,(s.cross i).mp u⟩

theorem periodic_line : ∃ i p, 2 ≤ p ∧ ∀ k, w (i+k*p) = w i := by
  obtain ⟨i,hi,plus,minus⟩ := s.start
  have big := s.big
  by_cases f : ∃ j, 2 ≤ j ∧ e j = d ∧ e (j+d) = d-1
  · have edge (j : ℕ) (hj : 2 ≤ j) (w' : w j = w i) : e j = d+1 := by
      have no : e j ≠ d-1 := fun z => s.opposite _ _ w' z plus
      have := s.gaps j
      by_contra! bad
      have v : e j = d := by omega
      have k := s.returnEq j
      rw [v] at k
      have n : e (j+d) ≠ d-1 := fun z => s.opposite _ _ (k.symm.trans w') z plus
      have := s.gaps (j+d)
      have := s.not_together v
      exact s.exclusive ⟨f,j,hj,v,by omega⟩
    refine ⟨i,d+1,by omega,?_⟩
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have z := s.returnEq (i+k*(d+1))
      rw [edge _ (by omega) ih] at z
      rw [Nat.succ_mul,← Nat.add_assoc,← z]
      exact ih
  · have edge (j : ℕ) (hj : 2 ≤ j) (w' : w j = w (i+1)) : e j = d-1 := by
      have no := s.opposite _ _ w'.symm minus
      have := s.gaps j
      by_contra! bad
      have v : e j = d := by omega
      have k := s.returnEq j
      rw [v] at k
      have := s.opposite _ _ (w'.symm.trans k) minus
      have := s.gaps (j+d)
      have := s.not_together v
      exact f ⟨j,hj,v,by omega⟩
    refine ⟨i+1,d-1,by omega,?_⟩
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have z := s.returnEq (i+1+k*(d-1))
      rw [edge _ (by omega) ih] at z
      rw [Nat.succ_mul,← Nat.add_assoc,← z]
      exact ih
end Sticks

theorem lower (d : ℕ) (hd : 5 ≤ d) : Lower d := by
  intro w bal
  by_contra bad
  have sp := Sparse.of_not hd bad
  obtain ⟨e,h⟩ := build_sticks sp bal
  obtain ⟨i,p,hp,line⟩ := h.periodic_line
  have fc := aligned_all bal hp (by omega : 0 < d+1) sp.full sp.adj line
  obtain ⟨a,sq⟩ := square bal fc
  have L := Nat.factorial_pos ((d+1)*p+1)
  exact bad ⟨a,_,_,L,sq,Nat.le_mul_of_pos_left _ (by omega)⟩

end
end Balance
