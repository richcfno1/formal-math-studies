import ShortPanels
import Examples

noncomputable section
namespace Commons

open Finset Filter Topology
open scoped Classical

variable {J : Type} [Fintype J] [Nonempty J]

variable {A B D : Tech J} {c : J → ℝ} {d : ℝ} {S T K : Finset ℝ}

variable {I : Type} [Fintype I] {δ η : I → ℝ} {X Q : I → J → ℝ} {g : J → ℝ}
variable {L : Finset I}

/-- Forward solution, observable diagnosis and an exact nearby family on failure. -/
theorem diagnosis (hA : Interior A) (hc : Positive c) (hδ : Discounts δ)
    (g : J → ℝ) (L : Finset I) :
    ∃ X, Nash A g c δ X ∧ (∀ Y, Nash A g c δ Y → Y = X) ∧
      (Identified A g c X δ L ↔ RankTest X c L) ∧
      (RankTest X c L ↔ Cyclic A c ∧ Enough A (support δ) (L.image δ)) ∧
      (¬ RankTest X c L → ∃ (D : Tech J) (a : ℝ → ℝ),
        Function.Injective (fun t : ℝ => A+t • D) ∧
        ∀ᶠ t : ℝ in 𝓝 0, Matches g c X δ L (A+t • D) (drift δ a t)) := by
  obtain ⟨X,hx,hu⟩ := equilibrium_unique hA hc hδ g
  have e := data_only (L := L) hA hc hδ hx
  exact ⟨X,hx,hu,e,e.symm.trans (identification hA hc hδ hx),
    fun h => ambiguity_interval hA hc hδ hx (mt e.mp h)⟩

end Commons
