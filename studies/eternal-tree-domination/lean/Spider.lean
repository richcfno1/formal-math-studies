import Parity

namespace Guards

open SimpleGraph

namespace Spider

abbrev Ray (m l : ℕ) := Fin m × Fin l
abbrev V (m l : ℕ) := Option (Ray m l)

variable {m l : ℕ}

def parent (u : Ray m l) : V m l :=
  if u.2.val=0 then none else some (u.1,⟨u.2.val-1,by omega⟩)

def depth : V m l → ℕ
  | none => 0
  | some u => u.2.val+1

theorem rises (u : Ray m l) : depth (parent u)=u.2.val := by
  unfold parent
  split <;> simp [depth] <;> omega

theorem distinct (u : Ray m l) : some u ≠ parent u := by
  intro e
  have h := congrArg depth e
  rw [rises] at h
  simp [depth] at h

def tree (m l : ℕ) : SimpleGraph (V m l) where
  Adj x y := ∃ u : Ray m l, (x=some u ∧ y=parent u) ∨ (x=parent u ∧ y=some u)
  symm := ⟨by rintro x y ⟨u,h⟩; exact ⟨u,h.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨u,⟨rfl,e⟩|⟨e,rfl⟩⟩ <;> exact distinct u e⟩

theorem edge (u : Ray m l) : (tree m l).Adj (some u) (parent u) :=
  ⟨u,Or.inl ⟨rfl,rfl⟩⟩

theorem reaches (x : V m l) : (tree m l).Reachable none x := by
  cases x with
  | none => exact .rfl
  | some u => exact (reaches (parent u)).trans (edge u).symm.reachable
termination_by depth x
decreasing_by rw [rises]; exact Nat.lt_succ_self _

theorem connected (m l : ℕ) : (tree m l).Connected :=
  ((tree m l).connected_iff_exists_forall_reachable).mpr ⟨none,reaches⟩

theorem isTree (m l : ℕ) : (tree m l).IsTree := by
  have c := connected m l
  refine isTree_iff_connected_and_card.mpr ⟨c,le_antisymm ?_ c.card_vert_le_card_edgeSet_add_one⟩
  let f (u : Ray m l) : (tree m l).edgeSet := ⟨s(some u,parent u),edge u⟩
  have s : Function.Surjective f := by
    rintro ⟨e,h⟩
    induction e using Sym2.inductionOn with
    | mk x y =>
      obtain ⟨u,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := ((tree m l).mem_edgeSet).mp h
      · exact ⟨u,rfl⟩
      · exact ⟨u,Subtype.ext Sym2.eq_swap⟩
  have d := Nat.card_le_card_of_surjective f s
  apply (Nat.add_le_add_right d 1).trans
  simp [V,Nat.card_eq_fintype_card]

def D : V m l → V m l → ℕ
  | none, y => depth y
  | some u, none => u.2.val+1
  | some u, some v =>
    if u.1=v.1 then (u.2.val-v.2.val)+(v.2.val-u.2.val) else u.2.val+v.2.val+2

theorem change_one (x : V m l) (u : Ray m l) :
    D x (some u) ≤ D x (parent u)+1 ∧ D x (parent u) ≤ D x (some u)+1 := by
  cases x with
  | none => simp only [D,rises]; simp [depth]; omega
  | some v =>
    unfold parent
    split <;> simp [D] <;> split <;> omega

theorem lipschitz (x y z : V m l) (a : (tree m l).Adj y z) : D x y ≤ D x z+1 := by
  obtain ⟨u,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := a
  · exact (change_one x u).1
  · exact (change_one x u).2

theorem lower (x y : V m l) : D x y ≤ (tree m l).dist x y := by
  by_cases e : y=x
  · subst y
    cases x <;> simp [D,depth]
  obtain ⟨z,a,b⟩ := step (connected m l) e
  have i := lower x z
  have t := lipschitz x y z a
  rw [dist_comm (u:=y),dist_comm (u:=z)] at b
  omega
termination_by (tree m l).dist x y
decreasing_by rw [dist_comm (u:=y),dist_comm (u:=z)] at b; omega

theorem radius (x : V m l) : (tree m l).dist none x=depth x := by
  refine le_antisymm ?_ (lower none x)
  cases x with
  | none => simp [depth]
  | some u =>
    have t := triangle (connected m l) none (parent u) (some u)
    rw [radius (parent u),dist_eq_one_iff_adj.mpr (edge u).symm,rises] at t
    exact t
termination_by depth x
decreasing_by rw [rises]; exact Nat.lt_succ_self _

theorem size (x : V m l) : depth x ≤ l := by
  cases x <;> simp [depth]

theorem diameter (x y : V m l) : (tree m l).dist x y ≤ 2*l := by
  have t := triangle (connected m l) x none y
  rw [dist_comm (u:=x) (v:=none),radius,radius] at t
  have := size x
  have := size y
  omega

end Spider
end Guards
