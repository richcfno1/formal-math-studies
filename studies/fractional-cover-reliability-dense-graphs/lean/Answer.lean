import Five
import Triangles

namespace FRel

open SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {G : SimpleGraph V}
variable {t : ℕ}

/-- Exactly two fixed interior points already exclude a uniform optimum. -/
theorem impossible (l : 3 ≤ t) (u : t+2 ≤ Fintype.card V) :
    ∃ p q x y : ℝ, Interior p q ∧ Interior x y ∧
      ∀ H : SimpleGraph V, Class H (size (Fintype.card V) t) →
        ¬ (Test H (size (Fintype.card V) t) p q ∧ Test H (size (Fintype.card V) t) x y) := by
  have h := smallEps (Fintype.card V)
  exact ⟨_,_,_,_,h.first,h.second,fun _ g => twoPoints l u h g⟩

theorem alternatives (n : 5 ≤ Fintype.card V) (g : Class G (size (Fintype.card V) 3)) :
    (Test G (size (Fintype.card V) 3) (eps (Fintype.card V)) (1/2) ↔ ∃ v, Center G v) ∧
    (Test G (size (Fintype.card V) 3) ((1-eps (Fintype.card V))/2)
      (eps (Fintype.card V)) ↔ Triple G) :=
  ⟨bestFirst (t:=3) le_rfl n rfl (smallEps _) g, bestSecond n (smallEps _) g⟩

end
end FRel
