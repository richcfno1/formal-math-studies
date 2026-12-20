import Answer

namespace Triple

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
local notation "N" => Fintype.card V

def K (n : ℕ) := completeBipartiteGraph (Fin (n/2)) (Fin (n-n/2))

theorem orderK (n : ℕ) : Fintype.card (Fin (n/2) ⊕ Fin (n-n/2)) = n := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega

theorem balancedK (n : ℕ) : Balanced (K n) := by
  let i := Sum.inl (β:=Fin (n-n/2)) (α:=Fin (n/2))
  refine ⟨univ.image i,?_,?_⟩
  · rw [card_image_of_injective _ (show Function.Injective i from Sum.inl_injective),
      card_univ,Fintype.card_fin,orderK]
  intro x y
  cases x <;> cases y <;> simp [K,i]

theorem canonical (h : Balanced G) : Nonempty (G ≃g K N) := by
  obtain ⟨A,c,p⟩ := h
  let U := {x : V // x ∈ A}
  let W := {x : V // x ∉ A}
  have a : Fintype.card U = N/2 := (Fintype.card_coe A).trans c
  have b : Fintype.card W = N-N/2 := (Fintype.card_subtype_compl (fun x => x ∈ A)).trans
    (congrArg (N-·) a)
  have iso : completeBipartiteGraph U W ≃g G := by
    refine ⟨Equiv.sumCompl (fun x => x ∈ A),?_⟩
    intro x y
    cases x with
    | inl u => cases y with
      | inl v => rw [p]; simp [Equiv.sumCompl,u.property,v.property]
      | inr v => rw [p]; simp [Equiv.sumCompl,u.property,v.property]
    | inr u => cases y with
      | inl v => rw [p]; simp [Equiv.sumCompl,u.property,v.property]
      | inr v => rw [p]; simp [Equiv.sumCompl,u.property,v.property]
  exact ⟨iso.symm.trans (SimpleGraph.completeBipartiteGraphCongr
    (Fintype.equivFinOfCardEq a) (Fintype.equivFinOfCardEq b))⟩

theorem transport {W : Type} [Fintype W] {H : SimpleGraph W}
    (h : Balanced H) (e : G ≃g H) : Balanced G := by
  obtain ⟨A,c,p⟩ := h
  let B := A.image e.symm
  have s (x : V) : x ∈ B ↔ e x ∈ A := by
    constructor
    · intro t
      obtain ⟨y,a,rfl⟩ := mem_image.mp t
      simpa using a
    intro t
    exact mem_image.mpr ⟨e x,t,e.symm_apply_apply x⟩
  refine ⟨B,?_,?_⟩
  · rw [Fintype.card_congr e.toEquiv,←c]
    exact card_image_of_injective _ e.symm.injective
  intro u v
  rw [s u,s v,←e.map_adj_iff,p]

theorem result (h : 4 ≤ N) (f : NoTriangle G) :
    TSO G ≤ TSO (K N) ∧ (TSO G = TSO (K N) ↔ Nonempty (G ≃g K N)) := by
  have n : 4 ≤ Fintype.card (Fin (N/2) ⊕ Fin (N-N/2)) := by rw [orderK]; exact h
  have a := value n (balancedK N)
  rw [orderK] at a
  have b := upper h f
  refine ⟨by linarith,?_,?_⟩
  · intro t
    exact canonical ((sharp h f).mp (by rw [t,a]))
  rintro ⟨e⟩
  linarith [value h (transport (balancedK N) e)]

end
end Triple
