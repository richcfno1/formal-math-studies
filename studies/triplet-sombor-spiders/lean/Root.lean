import Wedge

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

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

theorem closer (h : G.IsTree) (a : G.Adj x y) (b : G.Adj x z)
    (p : G.dist x w=G.dist y w+1) (q : G.dist x w=G.dist z w+1) : y=z := by
  obtain ⟨u,_,d⟩ := h.connected.exists_path_of_dist y w
  obtain ⟨v,_,e⟩ := h.connected.exists_path_of_dist z w
  have hu := (Walk.cons a u).isPath_of_length_eq_dist (by rw [Walk.length_cons,d,p])
  have hv := (Walk.cons b v).isPath_of_length_eq_dist (by rw [Walk.length_cons,e,q])
  simpa using congrArg Walk.snd ((h.existsUnique_path x w).unique hu hv)

structure Rooted (G : SimpleGraph V) where
  root : V
  tree : G.IsTree
  par : V → V
  back : ∀ x, x ≠ root → G.Adj x (par x) ∧ G.dist x root=G.dist (par x) root+1

theorem rootAt (h : G.IsTree) (r : V) : ∃ R : Rooted G, R.root=r := by
  have p (v : V) : ∃ w, v ≠ r → G.Adj v w ∧ G.dist v r=G.dist w r+1 := by
    by_cases z : v=r
    · exact ⟨v,fun a => (a z).elim⟩
    obtain ⟨w,a,b⟩ := step h.connected z
    exact ⟨w,fun _ => ⟨a,b⟩⟩
  choose f b using p
  exact ⟨⟨r,h,f,b⟩,rfl⟩

namespace Rooted

variable [Fintype V] (R : Rooted G)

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

theorem collect {A : Type} [AddCommMonoid A] (f : V → V → A) :
    ∑ x, ∑ y ∈ R.kids x, f x y=∑ y ∈ R.tail, f (R.par y) y := by
  simp only [kids,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

end Rooted
variable [Fintype V]
theorem degreePos (h : G.IsTree) (n : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp n
  obtain ⟨u,e⟩ := exists_ne v
  obtain ⟨z,a,_⟩ := step h.connected e.symm
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨z,by rw [mem_neighborFinset]; exact a⟩

namespace Rooted

variable (R : Rooted G)

include R

theorem sizeTail : R.tail.card + 1 = Fintype.card V := by
  simpa [tail] using Finset.card_erase_add_one (Finset.mem_univ R.root)

theorem split (g : V → ℝ) : (∑ v ∈ R.tail, g v) + g R.root = ∑ v, g v :=
  Finset.sum_erase_add _ _ (Finset.mem_univ _)

omit [Fintype V] in
theorem anti : NoTriangle G := by
  intro x y z a b c
  have i := R.tree.dist_eq_dist_add_one_of_adj x b
  rw [dist_eq_one_iff_adj.mpr a,dist_eq_one_iff_adj.mpr c.symm] at i
  omega

theorem first {x : V} (e : G.Adj R.root x) : R.par x = R.root :=
  (R.kid.mp (R.rootNbr ▸ (mem_neighborFinset _ _ _).mpr e)).2

theorem nextUp {x : V} (n : x ≠ R.root) (u : R.par x ≠ R.root) : 2 ≤ G.degree (R.par x) := by
  have h := Finset.card_pos.mpr (show (R.kids (R.par x)).Nonempty from ⟨x,R.kid.mpr ⟨n,rfl⟩⟩)
  have := R.count u
  omega

theorem tailCount : (∑ x ∈ R.tail, (R.kids x).card)+G.degree R.root+1=Fintype.card V := by
  have a := R.collect (A:=ℕ) (fun _ _ => 1)
  simp at a
  rw [← R.rootCount,tail,Finset.sum_erase_add _ (fun x => (R.kids x).card) (mem_univ R.root),a,R.sizeTail]

end Rooted

end
end Spider
