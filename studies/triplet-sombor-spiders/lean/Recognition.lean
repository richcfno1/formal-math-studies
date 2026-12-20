import Spine

namespace Spider

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}

namespace Rooted

variable (R : Rooted G)

def number (a : R.active.card=1) (x : V) : Fin (Fintype.card V) :=
  if h : x ∈ R.tips then
    ⟨Fintype.card V-G.degree R.root+1+(Fintype.equivFin R.tips ⟨x,h⟩).val,by
      have k := (Fintype.equivFin R.tips ⟨x,h⟩).isLt
      have := Fintype.card_coe R.tips
      have := R.tipCount a
      have := G.degree_lt_card_verts R.root
      omega⟩
  else
    ⟨G.dist x R.root,by
      have := R.tipCount a
      have := G.degree_lt_card_verts R.root
      have := R.depth a (R.onSpine.mpr h)
      omega⟩

theorem high (a : R.active.card=1) (k : x ∈ R.tips) :
    Fintype.card V-G.degree R.root < (R.number a x).val := by
  rw [number,dite_eq_left k]
  simp; omega

theorem label (a : R.active.card=1) (k : x ∉ R.tips) :
    (R.number a x).val = G.dist x R.root := by
  rw [number,dite_eq_right k]

theorem low (a : R.active.card=1) (k : x ∉ R.tips) :
    (R.number a x).val ≤ Fintype.card V-G.degree R.root := by
  rw [R.label a k]
  exact R.depth a (R.onSpine.mpr k)

theorem bijection (a : R.active.card=1) (clean : ∀ x, x ≠ R.root → G.degree x ≤ 2) :
    Function.Bijective (R.number a) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,(Fintype.card_fin _).symm⟩
  intro x y e
  by_cases s : x ∈ R.tips
  · by_cases t : y ∈ R.tips
    · have k : (Fintype.equivFin R.tips ⟨x,s⟩)=(Fintype.equivFin R.tips ⟨y,t⟩) := by
        rw [number,dite_eq_left s,number,dite_eq_left t] at e
        injection e with j
        exact Fin.ext (Nat.add_left_cancel j)
      exact congrArg Subtype.val ((Fintype.equivFin R.tips).injective k)
    have := R.high a s
    have := R.low a t
    omega
  by_cases t : y ∈ R.tips
  · have := R.low a s
    have := R.high a t
    omega
  apply R.level a clean (R.onSpine.mpr s) (R.onSpine.mpr t)
  rw [← R.label a s,← R.label a t,e]

theorem maps (a : R.active.card=1) (clean : ∀ x, x ≠ R.root → G.degree x ≤ 2) (x y : V) :
    (F (Fintype.card V) (G.degree R.root)).Adj (R.number a x) (R.number a y) ↔ G.Adj x y := by
  simp only [F]
  by_cases s : x ∈ R.tips
  · rw [R.tipEnd s,← R.tree.connected.dist_eq_zero_iff]
    have := R.high a s
    by_cases t : y ∈ R.tips
    · have := R.high a t
      have := dist_eq_one_iff_adj.mpr (R.onTip.mp t).1.symm
      omega
    have := R.label a t
    omega
  by_cases t : y ∈ R.tips
  · rw [adj_comm,R.tipEnd t,← R.tree.connected.dist_eq_zero_iff]
    have := R.high a t
    have := R.label a s
    omega
  rw [R.along a clean (R.onSpine.mpr s) (R.onSpine.mpr t)]
  have := R.low a s
  have := R.low a t
  have := R.label a s
  have := R.label a t
  omega

theorem recognize (a : R.active.card=1) (clean : ∀ x, x ≠ R.root → G.degree x ≤ 2) :
    Nonempty (G ≃g F (Fintype.card V) (G.degree R.root)) := by
  let e : G ≃g F (Fintype.card V) (G.degree R.root) :=
    { Equiv.ofBijective (R.number a) (R.bijection a clean) with
      map_rel_iff' := by intro x y; exact R.maps a clean x y }
  exact ⟨e⟩

end Rooted

theorem smallTree (h : G.IsTree) (m : 3 ≤ Fintype.card V) (u : ∀ x, G.degree x ≤ 2) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v,_,_,d,_⟩ := h.exists_ne_and_degree_eq_one
  obtain ⟨R,e⟩ := rootAt h v
  have k : G.degree R.root=1 := by rw [e,d]
  have a : R.active.card=1 := by
    have w : R.active.card ≤ (G.neighborFinset R.root).card := card_le_card (filter_subset _ _)
    rw [card_neighborFinset_eq_degree,k] at w
    have := R.activePos (by omega)
    omega
  have b := R.recognize a (fun x _ => u x)
  rw [k,F_one] at b
  exact b

end
end Spider
