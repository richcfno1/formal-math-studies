import Partitions

noncomputable section
namespace Kaprekar
open Finset


variable {r x y : ℕ} {u v : Triple}

theorem twice (h : x=2*y ∨ x+r=2*y) : (x:ZMod r)=2*(y:ZMod r) := by
  rcases h with h|h
  · rw [h]; push_cast; rfl
  have t := congrArg (Nat.cast : ℕ → ZMod r) h
  simpa using t

theorem opposite (h : x+2*y=r ∨ x+2*y=2*r) : (x:ZMod r)= -(2*(y:ZMod r)) := by
  apply eq_neg_of_add_eq_zero_left
  rcases h with h|h <;> simpa using congrArg (Nat.cast : ℕ → ZMod r) h

theorem double_step (h : Good u) (e : mass u=r) :
    Same (residues r (move u)) (scale 2 (residues r u)) := by
  obtain ⟨a,b,c⟩ := u
  have q := h.branch
  generalize move _ = v at *
  simp only [Good] at h
  simp only [mass] at e
  rcases q with ⟨e0,e1,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,e1,e2,rfl⟩ | ⟨e0,e1,rfl⟩ | ⟨e0,rfl⟩
  · left
    simp only [residues,scale,parts,out,List.map_cons,List.map_nil]
    rw [perm3]
    right; right; right; right; left; exact ⟨twice (by omega),twice (by omega),twice (by omega)⟩
  · right
    simp only [residues,scale,parts,out,List.map_cons,List.map_nil]
    rw [perm3]
    right; left; exact ⟨opposite (by omega),opposite (by omega),opposite (by omega)⟩
  · left
    simp only [residues,scale,parts,out,List.map_cons,List.map_nil]
    rw [perm3]
    right; left; exact ⟨twice (by omega),twice (by omega),twice (by omega)⟩
  · right
    simp only [residues,scale,parts,out,List.map_cons,List.map_nil]
    rw [perm3]
    right; right; right; right; left; exact ⟨opposite (by omega),opposite (by omega),opposite (by omega)⟩
  · right
    simp only [residues,scale,parts,out,List.map_cons,List.map_nil]
    rw [perm3]
    right; right; left; exact ⟨opposite (by omega),opposite (by omega),opposite (by omega)⟩
  · left
    simp only [residues,scale,parts,out,List.map_cons,List.map_nil]
    rw [perm3]
    left; exact ⟨twice (by omega),twice (by omega),twice (by omega)⟩

theorem orbit (h : Good u) (e : mass u=r) (j : ℕ) :
    Same (residues r (move^[j] u)) (scale (2^j) (residues r u)) := by
  induction j with
  | zero => rw [pow_zero,scale_one]; exact Same.refl _
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ',← scale_mul]
    exact (double_step (h.iter j).1 ((h.iter j).2.trans e)).trans (ih.scale _)

def returns (u : Triple) (j : ℕ) :=
  Same (residues (mass u) u) (scale (2^j) (residues (mass u) u))

theorem exact_test (h : Good u) (j : ℕ) : move^[j] u=u ↔ returns u j := by
  have p := orbit h rfl j
  constructor
  · intro t
    rw [t] at p
    exact p
  intro t
  exact oriented (h.iter j).1 h (h.iter j).2 rfl (p.trans t.symm)

end Kaprekar
