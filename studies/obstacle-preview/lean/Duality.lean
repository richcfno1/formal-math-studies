import Cutoff

noncomputable section
namespace Preview
variable {ι : Type*} [Fintype ι]

namespace Net
variable (G : Net ι)

variable [DecidableEq ι] (D : Data ι)

def lowerBound (k : ℕ) (t : ι) (r : ℝ) :=
  ∀ b, G.possible D k (target t b) → r ≤ b

theorem dual (k : ℕ) (t : ι) (r : ℝ) :
    G.lowerBound D k t r ↔ ∀ A : Finset ι, ∃ z : ℝ, 0 ≤ z ∧
      r + premium (G.price D A t) k z ≤ G.policy A D.W D.a t := by
  constructor
  · intro h A
    obtain ⟨S,z,hS,hz,_,_,he⟩ := tight (G.price_pos D A t) k
    refine ⟨z,hz,?_⟩
    rw [he, ← le_sub_iff_add_le]
    exact h _ ((G.synthesis D k t _).mpr ⟨A,S,hS,le_rfl⟩)
  · intro h b hb
    obtain ⟨A,S,hS,he⟩ := (G.synthesis D k t b).mp hb
    obtain ⟨z,hz,hd⟩ := h A
    linarith only [hd,he,majorant hS (G.price D A t) hz]

theorem design (k : ℕ) (t : ι) :
    ∃ (A S : Finset ι) (z : ℝ), S.card ≤ k ∧ 0 ≤ z ∧
      (∀ i ∈ S, z ≤ G.price D A t i) ∧ (∀ j ∉ S, G.price D A t j ≤ z) ∧
      G.val D S t = G.policy A D.W D.a t - premium (G.price D A t) k z ∧
      G.lowerBound D k t (G.val D S t) := by
  obtain ⟨T,hT,_,_,ht⟩ := G.optimum D t k
  obtain ⟨A,he⟩ := G.greedy_stop D.half (D.rad_nonneg T)
  obtain ⟨S,z,hs,hz,h₁,h₂,hp⟩ := tight (G.price_pos D A t) k
  have hl : G.val D T t ≤ G.val D S t :=
    (ht _).mp ((G.minimax D k _).mpr ⟨S,hs,le_rfl⟩)
  have hu := G.dominated A D.half (D.rad_nonneg S) t
  rw [G.policy_price] at hu
  have ha : G.val D T t = G.policy A D.W D.a t - ∑ j ∈ T, G.price D A t j := by
    rw [val,he,G.policy_price]
  have hm := majorant hT (G.price D A t) hz
  rw [hp] at hm
  have h : G.val D S t ≤ G.val D T t := hu.trans ((sub_le_sub_left hm _).trans ha.ge)
  refine ⟨A,S,z,hs,hz,h₁,h₂,?_,fun b hb => h.trans ((ht b).mp hb)⟩
  rw [hp]
  exact le_antisymm hu ((sub_le_sub_left hm _).trans (ha.ge.trans hl))

end Net
end Preview
