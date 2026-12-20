import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

namespace Harmonic

open SimpleGraph
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {x y z w : V}

def Total (G : SimpleGraph V) (S : Finset V) := ∀ v, ∃ u ∈ S, G.Adj v u

def Minimum (G : SimpleGraph V) (t : ℕ) :=
  (∃ S, Total G S ∧ S.card=t) ∧ ∀ S, Total G S → t ≤ S.card

def proposed (n t : ℕ) : ℚ :=
  (n-(3*(t:ℚ)-1)/2)*(2/((n:ℚ)-t+1))+
    ((t:ℚ)-1)/2*(2/((n:ℚ)-t+2)+7/6)

noncomputable def index [Fintype V] (G : SimpleGraph V) : ℚ :=
  ∑ x, ∑ y ∈ G.neighborFinset x, 1 / ((G.degree x : ℚ) + G.degree y)

def Conjectured := ∀ (U : Type) [Fintype U] (T : SimpleGraph U) (_ : T.IsTree)
  (t : ℕ), Minimum T t → proposed (Fintype.card U) t ≤ index T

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

theorem closer (h : G.IsTree) (a : G.Adj x y) (b : G.Adj x z)
    (p : G.dist x w=G.dist y w+1) (q : G.dist x w=G.dist z w+1) : y=z := by
  obtain ⟨u,_,d⟩ := h.connected.exists_path_of_dist y w
  obtain ⟨v,_,e⟩ := h.connected.exists_path_of_dist z w
  have hu := (Walk.cons a u).isPath_of_length_eq_dist (by rw [Walk.length_cons,d,p])
  have hv := (Walk.cons b v).isPath_of_length_eq_dist (by rw [Walk.length_cons,e,q])
  simpa using congrArg Walk.snd ((h.existsUnique_path x w).unique hu hv)

variable [Fintype V]

structure Rooted (G : SimpleGraph V) where
  root : V
  tree : G.IsTree
  size : 2 ≤ G.degree root
  largest : ∀ x, G.degree x ≤ G.degree root
  par : V → V
  back : ∀ x, x ≠ root → G.Adj x (par x) ∧ G.dist x root=G.dist (par x) root+1

theorem rootExists (h : G.IsTree) (n : 3 ≤ Fintype.card V) : Nonempty (Rooted G) := by
  have l : Nonempty V := h.connected.nonempty
  obtain ⟨r,_,u⟩ := Finset.exists_max_image Finset.univ (fun v : V => G.degree v) Finset.univ_nonempty
  have L (v : V) : G.degree v ≤ G.degree r := u v (Finset.mem_univ _)
  have d : 2 ≤ G.degree r := by
    by_contra z
    have b : (∑ x, G.degree x) ≤ ∑ _ : V, 1 :=
      Finset.sum_le_sum fun i _ => (L i).trans (by omega)
    rw [G.sum_degrees_eq_twice_card_edges] at b
    have q := h.card_edgeFinset
    simp at b
    omega
  have p (v : V) : ∃ w, v ≠ r → G.Adj v w ∧ G.dist v r=G.dist w r+1 := by
    by_cases z : v=r
    · exact ⟨v,fun a => (a z).elim⟩
    obtain ⟨w,a,b⟩ := step h.connected z
    exact ⟨w,fun _ => ⟨a,b⟩⟩
  choose f b using p
  exact ⟨r,h,d,L,f,b⟩

namespace Rooted

variable (R : Rooted G)

noncomputable def tail := (Finset.univ : Finset V).erase R.root

noncomputable def kids (x : V) := R.tail.filter (fun y => R.par y=x)

theorem kid {x y : V} : y ∈ R.kids x ↔ y ≠ R.root ∧ R.par y=x := by simp [kids,tail]

theorem child {x y : V} (h : y ∈ R.kids x) :
    G.Adj x y ∧ G.dist y R.root=G.dist x R.root+1 := by
  obtain ⟨n,rfl⟩ := (R.kid).mp h
  exact ⟨(R.back y n).1.symm,(R.back y n).2⟩

theorem up {x y : V} (a : G.Adj x y) (b : G.dist y R.root=G.dist x R.root+1) :
    y ∈ R.kids x := by
  have e : y ≠ R.root := by rintro rfl; simp at b
  exact (R.kid).mpr ⟨e,closer R.tree (R.back y e).1 a.symm (R.back y e).2 b⟩

theorem rootNbr : G.neighborFinset R.root=R.kids R.root := by
  ext y
  rw [mem_neighborFinset]
  refine ⟨fun e => R.up e ?_,fun g => (R.child g).1⟩
  rw [dist_self,dist_eq_one_iff_adj.mpr e.symm]

theorem notChild {x : V} (n : x ≠ R.root) : R.par x ∉ R.kids x := by
  intro h
  have := (R.child h).2
  have := (R.back x n).2
  omega

theorem nbr {x : V} (n : x ≠ R.root) :
    G.neighborFinset x=insert (R.par x) (R.kids x) := by
  ext y
  rw [mem_neighborFinset,Finset.mem_insert]
  constructor
  · intro a
    have z := R.tree.dist_eq_dist_add_one_of_adj R.root a
    rw [dist_comm (u:=R.root),dist_comm (u:=R.root)] at z
    rcases z with z|z
    · exact Or.inl (closer R.tree a (R.back x n).1 z (R.back x n).2)
    exact Or.inr (R.up a z)
  rintro (rfl|g)
  · exact (R.back x n).1
  exact (R.child g).1

theorem rootCount : (R.kids R.root).card=G.degree R.root :=
  R.rootNbr ▸ G.card_neighborFinset_eq_degree _

theorem count {x : V} (n : x ≠ R.root) : (R.kids x).card+1=G.degree x := by
  rw [← G.card_neighborFinset_eq_degree,R.nbr n,Finset.card_insert_of_notMem (R.notChild n)]

theorem parLarge {x : V} (n : x ≠ R.root) : 2 ≤ G.degree (R.par x) := by
  by_cases e : R.par x=R.root
  · rw [e]; exact R.size
  have y : x ∈ R.kids (R.par x) := (R.kid).mpr ⟨n,rfl⟩
  have h := Finset.card_pos.mpr ⟨x,y⟩
  rw [← R.count e]
  omega

theorem collect {A : Type} [AddCommMonoid A] (f : V → V → A) :
    ∑ x, ∑ y ∈ R.kids x, f x y=∑ y ∈ R.tail, f (R.par y) y := by
  simp only [kids,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

end Rooted
end Harmonic
