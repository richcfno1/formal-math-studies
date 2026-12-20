import Crossing

/-! A partition by the nonempty fibers of a map. -/
namespace DeltaTotal
open Finset
open scoped Classical
noncomputable section
variable {V K : Type} [Fintype V]
def keys (c : V → K) := univ.image c
def part (c : V → K) (i : K) := univ.filter (fun x => c x = i)
def blocks (c : V → K) (J : Finset K) := univ.filter (fun x => c x ∈ J)
def budget (G : Graph V) (c : V → K) := ∑ i ∈ keys c, G.cost (part c i)
def Closed (G : Graph V) (c : V → K) := ∀ x y, G.adj x y → c x = c y
def Partners (G H : Graph V) (c : V → K) :=
  ∀ i ∈ keys c, Opposite G H (part c i)
def Shared (G H : Graph V) (c : V → K) :=
  ∀ x y, c x ≠ c y → (G.adj x y ↔ H.adj x y)

variable {G H : Graph V} {c : V → K} {i j : K} {x : V}

theorem key (c : V → K) (x : V) : c x ∈ keys c := mem_image_of_mem _ (mem_univ x)

theorem mem_part : x ∈ part c i ↔ c x = i := by simp [part]

theorem in_own (c : V → K) (x : V) : x ∈ part c (c x) := mem_part.mpr rfl

theorem nonempty (p : i ∈ keys c) : (part c i).Nonempty := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp p
  exact ⟨_,in_own c x⟩

theorem blocks_all (c : V → K) : blocks c (keys c) = univ := by
  ext x; simp [blocks,key]

theorem blocks_insert (c : V → K) (i : K) (J : Finset K) :
    blocks c (insert i J) = part c i ∪ blocks c J := by
  ext x; simp [blocks,part]

theorem sum_card (D : Finset V) (c : V → K) :
    ∑ i ∈ keys c, #(D.filter (fun x => c x = i)) = #D :=
  (card_eq_sum_card_fiberwise (fun x _ => key c x)).symm

theorem Graph.Live.blocks_le (g : G.Live) (c : V → K) (J : Finset K) :
    G.cost (blocks c J) ≤ ∑ i ∈ J, G.cost (part c i) := by
  induction J using Finset.induction_on with
  | empty =>
    simpa [blocks] using g.bound (∅ : Finset V)
  | @insert i J d ih =>
    rw [blocks_insert,sum_insert d]
    exact (g.subadd ..).trans (Nat.add_le_add_left ih _)

theorem Graph.Live.upper (g : G.Live) (c : V → K) : G.gamma ≤ budget G c := by
  simpa [blocks_all,Graph.gamma,budget] using g.blocks_le c (keys c)

theorem Closed.exact (p : Closed G c) (g : G.Live) : G.gamma = budget G c := by
  apply le_antisymm (g.upper c)
  obtain ⟨D,a,e⟩ := g.minimizer univ
  rw [Graph.gamma,← e,← sum_card D c,budget]
  refine sum_le_sum ?_
  intro i _
  apply Graph.cost_le
  intro x u
  obtain ⟨y,v,b⟩ := a x (mem_univ x)
  exact ⟨y,mem_filter.mpr ⟨v,(p x y b).symm.trans (mem_part.mp u)⟩,b⟩

theorem Closed.inside (p : Closed G c) (g : G.Live) (i : K) : Inside G (part c i) := by
  intro x u
  obtain ⟨y,a⟩ := g x
  exact ⟨y,mem_part.mpr ((p _ _ a).symm.trans (mem_part.mp u)),a⟩

theorem Closed.outside (p : Closed G c) {x y : V} (u : x ∈ part c i) (a : G.adj x y) :
    y ∈ part c i := mem_part.mpr ((p _ _ a).symm.trans (mem_part.mp u))

theorem Graph.Live.separated (g : G.Live) (eq : G.gamma = budget G c)
    (u : i ∈ keys c) (v : j ∈ keys c) (d : i ≠ j) :
    Separated G (part c i) (part c j) := by
  let J := ((keys c).erase i).erase j
  have b : j ∈ (keys c).erase i := mem_erase.mpr ⟨d.symm,v⟩
  have h : insert i (insert j J) = keys c := by unfold J; rw [insert_erase b,insert_erase u]
  have l := g.subadd (part c i ∪ part c j) (blocks c J)
  rw [union_assoc,← blocks_insert,← blocks_insert,h,blocks_all] at l
  have y := g.blocks_le c J
  have a : G.gamma = G.cost (part c i) + (G.cost (part c j) + ∑ k ∈ J, G.cost (part c k)) := by
    unfold J
    rw [add_sum_erase _ (fun k => G.cost (part c k)) b,
      add_sum_erase _ (fun k => G.cost (part c k)) u]
    exact eq
  unfold Separated
  unfold Graph.gamma at a
  omega

end
end DeltaTotal
