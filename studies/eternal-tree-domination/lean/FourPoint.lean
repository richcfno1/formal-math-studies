import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Finite

namespace Guards

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {x y z w : V}

theorem triangle (h : G.Connected) (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w :=
  h.dist_triangle

theorem step (h : G.Connected) (e : x ≠ y) :
    ∃ z, G.Adj x z ∧ G.dist x y=G.dist z y+1 := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist x y
  cases p with
  | nil => exact (e rfl).elim
  | @cons x z y a p =>
    have d := dist_le p
    have f := triangle h x z y
    rw [dist_eq_one_iff_adj.mpr a] at f
    rw [Walk.length_cons] at hp
    exact ⟨z,a,by omega⟩

theorem cut (h : G.Connected) (i : ℕ) (a : i ≤ G.dist x y) :
    ∃ z, G.dist x z=i ∧ G.dist z y+i=G.dist x y := by
  induction i generalizing x with
  | zero => exact ⟨x,dist_self,by simp⟩
  | succ i ih =>
    obtain ⟨z,p,q⟩ := step h (x:=x) (y:=y) (by rintro rfl; simp at a)
    obtain ⟨w,u,v⟩ := ih (x:=z) (by omega)
    have s := triangle h x z w
    have t := triangle h x w y
    rw [dist_eq_one_iff_adj.mpr p] at s
    exact ⟨w,by omega,by omega⟩

theorem closer (h : G.IsTree) (a : G.Adj x y) (b : G.Adj x z)
    (p : G.dist x w=G.dist y w+1) (q : G.dist x w=G.dist z w+1) : y=z := by
  obtain ⟨u,_,d⟩ := h.connected.exists_path_of_dist y w
  obtain ⟨v,_,e⟩ := h.connected.exists_path_of_dist z w
  have hu := (Walk.cons a u).isPath_of_length_eq_dist (by rw [Walk.length_cons,d,p])
  have hv := (Walk.cons b v).isPath_of_length_eq_dist (by rw [Walk.length_cons,e,q])
  simpa using congrArg Walk.snd ((h.existsUnique_path x w).unique hu hv)

theorem opposite {x y z w : V} (h : G.IsTree) (a : G.Adj x y)
    (p : G.dist x w=G.dist y w+1) (q : G.dist y z=G.dist x z+1) :
    G.dist w z=G.dist x w+G.dist x z := by
  by_cases e : x=z
  · subst z
    rw [dist_self,dist_comm (u:=w)]
    simp
  obtain ⟨v,b,r⟩ := step h.connected e
  have ne : v ≠ y := by rintro rfl; omega
  have t : G.dist v w=G.dist x w+1 := by
    have u := h.dist_eq_dist_add_one_of_adj w b
    rw [dist_comm (u:=w),dist_comm (u:=w)] at u
    exact u.resolve_left (fun d => ne (closer h b a d p))
  have d := opposite h b.symm t r
  omega
termination_by G.dist x z
decreasing_by omega

theorem four (h : G.IsTree) (a b c d : V) :
    G.dist a b + G.dist c d ≤
    max (G.dist a c + G.dist b d) (G.dist a d + G.dist b c) := by
  by_cases e : a=b
  · subst b
    have z := triangle h.connected c a d
    rw [dist_comm (u:=c) (v:=a)] at z
    rw [dist_self]
    omega
  obtain ⟨v,p,q⟩ := step h.connected e
  have s := h.dist_eq_dist_add_one_of_adj c p
  have t := h.dist_eq_dist_add_one_of_adj d p
  rw [dist_comm (u:=c),dist_comm (u:=c)] at s
  rw [dist_comm (u:=d),dist_comm (u:=d)] at t
  rcases s with s|s
  · rcases t with t|t
    · have i := four h v b c d
      omega
    · have i := opposite h p q t
      have j := triangle h.connected c a d
      rw [dist_comm (u:=c) (v:=a)] at j
      omega
  · have i := opposite h p q s
    have j := triangle h.connected c a d
    rw [dist_comm (u:=c) (v:=a)] at j
    omega
termination_by G.dist a b
decreasing_by omega

end Guards
