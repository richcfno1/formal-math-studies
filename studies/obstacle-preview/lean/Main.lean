import Variational
import Duality
import Diminishing
import Coverage
import Greedy

noncomputable section
namespace Preview
variable {ι : Type*} [Fintype ι]

namespace Net
variable (G : Net ι)

variable [DecidableEq ι] (D : Data ι)

/-- Every policy touching a globally optimal design prices all its sensors
correctly. An unused slot forces all unselected prices to vanish. -/
theorem support_prices {S A : Finset ι} {k : ℕ} {t : ι} (hS : S.card ≤ k)
    (h : G.lowerBound D k t (G.val D S t))
    (ha : G.val D S t = G.policy A D.W (D.rad S) t) :
    ∃ z : ℝ, 0 ≤ z ∧ (S.card:ℝ)*z = (k:ℝ)*z ∧
      (∀ i ∈ S, z ≤ G.price D A t i) ∧ ∀ i ∉ S, G.price D A t i ≤ z := by
  apply threshold (G.price_pos D A t) hS
  intro T hT
  have hb := h (G.policy A D.W D.a t - ∑ j ∈ T, G.price D A t j)
    ((G.synthesis D k t _).mpr ⟨A,T,hT,le_rfl⟩)
  rw [ha,G.policy_price] at hb
  exact (sub_le_sub_iff_left _).mp hb

/-- A necessary condition on the zero transcript of every optimal tree. -/
theorem optimal_tree {k : ℕ} {t : ι} {r : ℝ} {A : (ι → ℝ) → ι → ℝ}
    (hb : G.lowerBound D k t r) (ht : Reads k A)
    (he : ∀ f y, D.valid f y → G.err D A f y t ≤ r) :
    ∃ S : Finset ι, S.card ≤ k ∧ (∀ y, (∀ i ∈ S, y i = 0) → A y = A 0) ∧
      G.val D S t = r ∧ G.lowerBound D k t (G.val D S t) ∧
      ∃ B : Finset ι, G.val D S = G.policy B D.W (D.rad S) ∧
        ∀ i ∈ S, ∀ j ∉ S, G.price D B t j ≤ G.price D B t i := by
  obtain ⟨S,hS,hs⟩ := zero_path ht
  obtain ⟨y,hy,hf,hg⟩ := D.indistinguishable S
  have hA := (hs y hy).trans (hs (-y) (fun i hi => by simp [hy i hi])).symm
  have h : G.val D S t ≤ r :=
    (G.pair_bound D S y hA t).trans (by linarith only [he _ _ hf, he _ _ hg])
  have eq := le_antisymm h (hb _ ((G.minimax D k _).mpr ⟨S,hS,le_rfl⟩))
  have hl : G.lowerBound D k t (G.val D S t) := eq.symm ▸ hb
  obtain ⟨B,hB⟩ := G.greedy_stop D.half (D.rad_nonneg S)
  obtain ⟨z,_,_,hi,hj⟩ := G.support_prices D hS hl (congrFun hB t)
  exact ⟨S,hS,hs,eq,hl,B,hB,fun i h₁ j h₂ => (hj j h₂).trans (hi i h₁)⟩

end Net
end Preview
