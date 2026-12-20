import Sticks

namespace Balance

open Finset
open scoped Classical
noncomputable section

namespace Sticks
variable {d : ℕ} {w : Word d} {e : ℕ → ℕ} (s : Sticks w e)
include s

theorem adjacent (i : ℕ) : e i ≠ e (i+1) := by
  have big := s.big
  have := s.gaps i
  intro h
  apply s.pair i (e i) (by omega) (by omega) (s.returnEq i)
  rw [Nat.add_right_comm i, h]
  exact s.returnEq (i+1)

theorem collide (i : ℕ) : e i ≠ e (i+1)+1 := by
  intro z
  have u := s.returnEq i
  rw [z,Nat.add_comm (e (i+1)) 1,← Nat.add_assoc,← s.returnEq] at u
  exact s.adj i u.symm

theorem cross (i : ℕ) : e i = d+1 ↔ e (i+1) = d-1 := by
  have := s.gaps i
  have := s.gaps (i+1)
  have := s.adjacent i
  have := s.collide i
  have := s.big
  omega

theorem right {i : ℕ} (v : e i = d) : e (i+1) = d+1 := by
  have := s.gaps (i+1)
  have := s.adjacent i
  have := s.collide i
  omega

theorem left {i : ℕ} (hi : 0 < i) (v : e i = d) : e (i-1) = d-1 := by
  have h := s.adjacent (i-1)
  have k := s.collide (i-1)
  rw [Nat.sub_add_cancel hi] at h k
  have := s.gaps (i-1)
  omega

theorem jump {i : ℕ} (v : e i = d) : e (i+d+2) ≠ d-1 := by
  have u := s.right v
  have j := s.returnEq (i+1)
  rw [u,show i+1+(d+1)=i+d+2 by omega] at j
  intro l
  exact s.opposite _ _ j.symm l u

theorem not_together {i : ℕ} (v : e i = d) : e (i+d) ≠ d := by
  intro v'
  exact s.jump v ((s.cross (i+d+1)).mp (s.right v'))

theorem propagates_short {i : ℕ} (v : e i = d) (f : e (i+d) = d-1) :
    e (i+(d+1)) = d ∧ e (i+(d+1)+d) = d-1 := by
  have n := s.jump v
  have z := s.cross (i+d+1)
  rw [show i+d+1+1=i+d+2 by omega] at z
  have := s.adjacent (i+d)
  have := s.gaps (i+d+1)
  have next : e (i+(d+1)) = d := by rw [← Nat.add_assoc]; omega
  refine ⟨next,?_⟩
  have w1 := (s.cross (i+1)).mp (s.right v)
  have w2 := s.returnEq (i+1+1)
  have u := s.returnEq (i+(d+1))
  have := s.big
  rw [w1,show i+1+1+(d-1)=i+(d+1) by omega] at w2
  rw [next] at u
  have := s.opposite _ _ (w2.trans u) w1
  have := s.not_together next
  have := s.gaps (i+(d+1)+d)
  omega

theorem propagates_long {i : ℕ} (hi : 2 ≤ i) (v : e i = d) (f : e (i+d) = d+1) :
    e (i+(d-1)) = d ∧ e (i+(d-1)+d) = d+1 := by
  have big := s.big
  have l := s.left (show 0 < i by omega) v
  have first := s.returnEq (i-1)
  rw [l,show i-1+(d-1)=i+d-2 by omega] at first
  have ns := s.opposite _ _ first l
  have z := s.cross (i+d-2)
  have a := s.adjacent (i+d-1)
  rw [show i+d-2+1=i+(d-1) by omega] at z
  rw [show i+d-1+1=i+d by omega, show i+d-1=i+(d-1) by omega] at a
  have := s.gaps (i+(d-1))
  have next : e (i+(d-1)) = d := by omega
  refine ⟨next,?_⟩
  have w1 := s.cross (i-2)
  rw [show i-2+1=i-1 by omega] at w1
  have w2 := s.returnEq (i-2)
  have u := s.returnEq (i+(d-1))
  rw [w1.mpr l,show i-2+(d+1)=i+(d-1) by omega] at w2
  rw [next] at u
  have t : e (i+(d-1)+d) ≠ d-1 :=
    fun z => s.opposite _ _ (w2.trans u).symm z (w1.mpr l)
  have := s.not_together next
  have := s.gaps (i+(d-1)+d)
  omega

theorem exclusive : ¬((∃ i, 2 ≤ i ∧ e i = d ∧ e (i+d) = d-1) ∧
    (∃ j, 2 ≤ j ∧ e j = d ∧ e (j+d) = d+1)) := by
  rintro ⟨⟨i,_,vi,li⟩,⟨j,hj,vj,lj⟩⟩
  have big := s.big
  have first (m : ℕ) :
      e (i+m*(d+1)) = d ∧ e (i+m*(d+1)+d) = d-1 := by
    induction m with
    | zero => simpa using And.intro vi li
    | succ m ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact s.propagates_short ih.1 ih.2
  have second (m : ℕ) :
      e (j+m*(d-1)) = d ∧ e (j+m*(d-1)+d) = d+1 := by
    induction m with
    | zero => simpa using And.intro vj lj
    | succ m ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact s.propagates_long (by omega) ih.1 ih.2
  let k := j+i*(d-1)
  have ik : i ≤ k := le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < d-1))
    (Nat.le_add_left _ _)
  let m := (k-i)/2
  have pos : 2*m ≤ k-i ∧ k-i ≤ 2*m+1 := by unfold m; omega
  have v := second (i+m)
  rw [Nat.add_mul,← Nat.add_assoc] at v
  change e (k+m*(d-1)) = d ∧ e (k+m*(d-1)+d) = d+1 at v
  have eq : m*(d+1)=m*(d-1)+2*m := by
    rw [show d+1=d-1+2 by omega,Nat.mul_add,Nat.mul_comm m 2]
  rcases (show k+m*(d-1) = i+m*(d+1) ∨ k+m*(d-1) = i+m*(d+1)+1 by omega) with a|a
  · rw [a] at v
    have := first m
    omega
  · rw [a] at v
    exact s.adjacent _ ((first m).1.trans v.1.symm)

end Sticks

end
end Balance
