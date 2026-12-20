import Translation

namespace Detect
namespace Lift
open Finset

set_option maxHeartbeats 1000000 in
theorem seams : ∀ (s : Bool) (i j : Base) (d : Level), (i,0) ≠ (j,d) →
    (neighbors (s,i,0) ∩ neighbors (s,j,d)).card ≤ 1 := by decide

theorem linear : net.Linear := by
  rintro ⟨s,i,u⟩ ⟨t,j,v⟩ ne
  by_cases same : s=t
  · subst t
    let r : Level := 0-u
    let A := net.N (s,i,u) ∩ net.N (s,j,v)
    have z : move r (s,i,u)=(s,i,0) := zero_shift _ _ _
    have sub : A.image (move r) ⊆ neighbors (s,i,0) ∩ neighbors (s,j,v+r) := by
      intro x hx
      obtain ⟨y,a,rfl⟩ := mem_image.mp hx
      have b := mem_inter.mp a
      have e := move_edge r b.1
      rw [z] at e
      exact mem_inter.mpr ⟨e,move_edge r b.2⟩
    have bad : (i,(0:Level)) ≠ (j,v+r) := by
      intro h
      apply ne
      apply injective r
      rw [z]
      exact congrArg (fun x : Half => (s,x)) h
    have card := (card_le_card sub).trans (seams _ _ _ _ bad)
    rw [card_image_of_injective _ (injective _)] at card
    exact card
  · apply card_le_one.mpr
    intro x hx _ _
    have e := mem_inter.mp hx
    have a : x.1 ≠ s := bip e.1
    have b : x.1 ≠ t := bip e.2
    cases s <;> cases t <;> cases e : x.1 <;> grind

end Lift
end Detect
