import Shape

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Zagreb
variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable [DecidableEq V] [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

abbrev nodes (k r : ℕ) := Option (Fin k) ⊕ (Fin k ⊕ Fin (r+1))

def joined {k r : ℕ} : Option (Fin k) → (Fin k ⊕ Fin (r+1)) → Prop
  | none, _ => True
  | some i, w => w = .inl i

def model (k r : ℕ) : SimpleGraph (nodes k r) where
  Adj x y := match x,y with
  | .inl a, .inr b => joined a b
  | .inr b, .inl a => joined a b
  | _,_ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

def L (k r : ℕ) : Finset (nodes k r) :=
  univ.image (Sum.inl : Option (Fin k) → (Option (Fin k) ⊕ (Fin k ⊕ Fin (r+1))))

def R (k r : ℕ) : Finset (nodes k r) :=
  univ.image (Sum.inr : (Fin k ⊕ Fin (r+1)) → (Option (Fin k) ⊕ (Fin k ⊕ Fin (r+1))))

theorem size_nodes (k r : ℕ) : Fintype.card (nodes k r) = 2 * (k + 1) + r := by
  simp [nodes]
  omega

theorem model_cut (k r : ℕ) : cut (model k r) (L k r) (R k r) := by
  refine ⟨⟨Set.disjoint_left.mpr ?_,?_⟩,eq_univ_of_forall ?_⟩
  · intro x
    cases x <;> simp [L,R]
  · intro x y h
    cases x <;> cases y <;> simp [model,L,R] at *
  · intro x
    cases x <;> simp [L,R]

theorem central_degree (k r : ℕ) : (model k r).degree (Sum.inl none) = k + 1 + r := by
  have eq : (model k r).neighborFinset (Sum.inl none) = R k r := by
    ext x
    rw [mem_neighborFinset]
    cases x <;> simp [model,joined,R]
  rw [← card_neighborFinset_eq_degree, eq]
  unfold R
  rw [card_image_of_injective _ Sum.inr_injective]
  simp
  omega

theorem endpoint_degree (k r : ℕ) (i : Fin k) :
    (model k r).degree (.inl (some i)) = 1 := by
  have eq : (model k r).neighborFinset (.inl (some i)) = {Sum.inr (.inl i)} := by
    ext x
    rw [mem_neighborFinset]
    cases x <;> simp [model,joined]
  rw [← card_neighborFinset_eq_degree,eq,card_singleton]

theorem model_tree (k r : ℕ) : (model k r).IsTree := by
  have reach (v : nodes k r) : (model k r).Reachable (.inl none) v := by
    cases v with
    | inr b => exact Adj.reachable (by trivial : (model k r).Adj (.inl none) (.inr b))
    | inl a =>
      cases a with
      | none => exact Reachable.refl _
      | some i =>
        have e : (model k r).Adj (.inl none) (.inr (.inl i)) := by trivial
        have f : (model k r).Adj (.inr (.inl i)) (.inl (some i)) := by rfl
        exact e.reachable.trans f.reachable
  let : Nonempty (nodes k r) := ⟨.inl none⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun x y => (reach x).symm.trans (reach y)⟩,?_⟩
  have es := isBipartiteWith_sum_degrees_eq_card_edges (model_cut k r).1
  unfold L at es
  rw [sum_image (Sum.inl_injective.injOn), Fintype.sum_option,central_degree] at es
  simp_rw [endpoint_degree] at es
  simp only [sum_const, card_univ, Fintype.card_fin,smul_eq_mul,mul_one] at es
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,size_nodes]
  have same : #(model k r).edgeFinset = Fintype.card (model k r).edgeSet := by
    simp [edgeFinset]
  omega


def partner {k r : ℕ} : Option (Fin k) → (Fin k ⊕ Fin (r+1))
  | none => .inr 0
  | some i => .inl i

theorem model_match (k r : ℕ) : matchingNumber (model k r) (k+1) := by
  let e : Fin (k+1) ≃ Option (Fin k) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Option (Fin k)) = k+1)).symm
  constructor
  · refine ⟨fun i => .inl (e i),fun i => .inr (partner (e i)),?_,?_,?_,?_⟩
    · exact Sum.inl_injective.comp e.injective
    · have p : Function.Injective (partner (k := k) (r := r)) := by
        intro a b
        cases a <;> cases b <;> simp [partner]
      exact Sum.inr_injective.comp (p.comp e.injective)
    · intros; simp
    · intro i
      cases h : e i <;> simp [model,joined,partner,h]
  · intro t ht
    have lo := matching_left ht (model_cut k r)
    unfold L at lo
    rw [card_image_of_injective _ Sum.inl_injective] at lo
    simpa using lo

end Zagreb
