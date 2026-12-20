import Mixing
import Project
import Map67
import Map85
import Map94

/-! # The complete positive integer wire regions of the table and its square -/

namespace Wire

theorem one_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Extracts table p q ↔ allowed p q := by
  constructor
  · exact fun h => (positive_limit hp hq (transfer backward h)).1
  intro h
  apply transfer forward
  rcases h with ⟨r,s⟩ | ⟨r,s⟩
  · exact smaller wires23 r s
  · exact smaller (swap_once wires23) r s

theorem two_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Extracts (square table) p q ↔ allowed₂ p q := by
  constructor
  · exact fun h => (positive_limit₂ hp hq (transfer (square_restriction backward) h)).1
  intro h
  apply transfer (square_restriction forward)
  rcases h with ⟨r,s⟩ | ⟨r,s⟩ | ⟨r,s⟩ | ⟨r,s⟩ | ⟨r,s⟩ | ⟨r,s⟩
  · exact smaller wires67 r s
  · exact smaller (swap_twice wires67) r s
  · exact smaller wires85 r s
  · exact smaller (swap_twice wires85) r s
  · exact smaller wires94 r s
  · exact smaller (swap_twice wires94) r s

def Maximum {E I J K : Type} [Fintype E] (P : Presentation E I J K) (m : ℕ) : Prop :=
  (∃ p q, 0 < p ∧ 0 < q ∧ Extracts P p q ∧ p * q = m) ∧
   ∀ p q, 0 < p → 0 < q → Extracts P p q → p * q ≤ m

theorem one_max : Maximum table 6 := by
  exact ⟨⟨2, 3, by decide, by decide, transfer forward wires23, rfl⟩,
    fun _ _ hp hq h => (positive_limit hp hq (transfer backward h)).2⟩

theorem two_max : Maximum (square table) 42 := by
  exact ⟨⟨6, 7, by decide, by decide, transfer (square_restriction forward) wires67, rfl⟩,
    fun _ _ hp hq h => (positive_limit₂ hp hq (transfer (square_restriction backward) h)).2⟩

theorem gain : Maximum table 6 ∧ Maximum (square table) 42 ∧
    (6 : ℕ)^2 < 42 ∧ (6 : ℕ)^3 < 3^5 ∧ (3 : ℕ)^10 < 42^3 :=
  ⟨one_max, two_max, by decide, by decide, by decide⟩

end Wire
