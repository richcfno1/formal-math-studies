import Embedding
import Change
import Spectral
import Minimum
import Sections

/-! Sharp reconstruction threshold and an induced counterexample. -/

namespace RectTest

theorem sharp_lower {L M : List (ℕ × ℕ)} (h : SameLine L M)
    (hl : edges L < 40) (hm : edges M < 40) : L.Perm M :=
  recover (lines_of_prices h) hl hm

def bottom (L : List (ℕ × ℕ)) := L ++ [(0,0)]

theorem bottom_edges (L : List (ℕ × ℕ)) : edges (bottom L) = edges L + 1 := by
  simp [edges,bottom]

theorem bottom_price (L : List (ℕ × ℕ)) (a b c : ℝ) :
    price (bottom L) a b c = price L a b c + 1 := by
  simp [price, value, bottom]

theorem remove_bottom {L M : List (ℕ × ℕ)} (h : SameLine (bottom L) (bottom M)) :
    SameLine L M := by
  intro a b c ha hb hc ht
  have e := h a b c ha hb hc ht
  rw [bottom_price, bottom_price] at e
  exact add_right_cancel e

theorem bottom_lower {L M : List (ℕ × ℕ)} (h : SameLine (bottom L) (bottom M))
    (hl : edges (bottom L) < 41) (hm : edges (bottom M) < 41) : L.Perm M := by
  rw [bottom_edges] at hl hm
  exact sharp_lower (remove_bottom h) (by omega) (by omega)

theorem same_line : SameLine X Y := by
  intro a b c ha hb hc ht
  exact line a b c (by linarith) ht

theorem same_profiles : Lines X Y := lines_of_prices same_line

theorem sharp_example :
    ∃ L M : List (ℕ × ℕ), edges L = 40 ∧ edges M = 40 ∧ ¬L.Perm M ∧
      SameLine L M ∧ ∀ a b c : ℝ, a < b+c → b < a+c → c < a+b →
      price M a b c < price L a b c := by
  let L := X.dropLast
  let M := Y.dropLast
  have hx : bottom L = X := by decide +revert
  have hy : bottom M = Y := by decide +revert
  refine ⟨L, M, ?_, ?_, ?_, ?_, ?_⟩
  · decide +revert
  · decide +revert
  · intro h
    apply distinct
    rw [← hx, ← hy]
    exact h.append_right _
  · apply remove_bottom
    rw [hx,hy]
    exact same_line
  · intro a b c ha hb hc
    have e := interior a b c ha hb hc
    rw [← hx, ← hy, bottom_price, bottom_price] at e
    exact (add_lt_add_iff_right _).mp e

theorem fifth_power_separation :
    inducedFifth X xLeft xRight ∧ inducedFifth Y yLeft yRight ∧
    edges X = 41 ∧ edges Y = 41 ∧ ¬X.Perm Y ∧ SameLine X Y ∧
    ∀ a b c : ℝ, a < b+c → b < a+c → c < a+b →
      ∀ n : ℕ, 0 < n → price Y a b c ^ n < price X a b c ^ n :=
  ⟨induced_X, induced_Y, sizes.1, sizes.2, distinct, same_line, powers⟩

/-- The layouts have intersection-closed realizations before any input
basis change. All scores obeying the two pricing rules agree on lines
and strictly distinguish the layouts on every nondegenerate triangle. -/
theorem closed_separation :
    realizes X rawXLeft rawXRight 27 ∧ realizes Y rawYLeft rawYRight 24 ∧
    ∀ a b c : ℝ, 0 < a+b+c → ∀ H, WireRules a b c H →
      ((a = b+c ∨ b = a+c ∨ c = a+b) → H X = H Y) ∧
      (a < b+c → b < a+c → c < a+b → H Y < H X) :=
  ⟨raw_X, raw_Y, fun _ _ _ ht _ h => ⟨spectral_line h ht, spectral_interior h⟩⟩

end RectTest
