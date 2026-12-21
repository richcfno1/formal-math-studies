import TableDefs

/-! # A table attaining equality with a nonempty heavy section -/

namespace Rectangle
open Finset

def sharpP : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}

def sharpW (x : Finset (Fin 2)) : ℕ := if x.card = 2 then 3 else 1

theorem sharp_closed : UC sharpP := by
  unfold UC
  decide

theorem sharp_merge : ∀ x ∈ sharpP, ∀ y ∈ sharpP,
    sharpW x + sharpW y ≤ sharpW (x ∪ y) + 4 := by
  decide

theorem sharp_rare : ∀ i : Fin 2, 2 * (∑ x ∈ sharpP with i ∈ x, sharpW x) ≤ 8 := by
  decide

-- The powerset has eight subfamilies, including the empty subfamily.
theorem sharp_small : ∀ Q ∈ sharpP.powerset, Q.Nonempty → UC Q →
    ∃ i : Fin 2, Q.card < 2 * (Q.filter fun x => i ∈ x).card := by
  unfold UC
  decide

theorem sharp_table : Table sharpP sharpW 8 4 where
  cap := by decide
  big := by decide
  many := by decide
  noempty := by decide
  closed := sharp_closed
  sizes := by decide
  merge := sharp_merge
  total := by decide
  gap := by decide
  rare := sharp_rare
  small := fun Q hQ hn _ hu => sharp_small Q (mem_powerset.mpr hQ) hn hu

theorem sharp_heavy : heavy sharpP sharpW 4 = {{0, 1}} := by
  decide

theorem sharp_cost : loss sharpW 8 4 (heavy sharpP sharpW 4) = 6 := by
  rw [sharp_heavy]
  decide

end Rectangle
