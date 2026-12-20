import Small
import Exceptions

namespace Cycles

/-- Constructive choice of the table and its parameter for every n ≥ 3. -/
theorem solution (n : ℕ) (hn : 3 ≤ n) :
    ∃ L, Optimal (4*n) L ∧ L.length = 2*n+1 := by
  by_cases hi : 24 ≤ n
  · let q := (n-24)/6
    have hs : n = 6*q+24 ∨
        n = 6*q+25 ∨
        n = 6*q+26 ∨
        n = 6*q+27 ∨
        n = 6*q+28 ∨
        n = 6*q+29 := by unfold q; omega
    rcases hs with h|h|h|h|h|h
    · exact ⟨_,sound (q := q) checked0 (by simp only [A.val]; omega) hn⟩
    · exact ⟨_,sound (q := q) checked1 (by simp only [A.val]; omega) hn⟩
    · exact ⟨_,sound (q := q) checked2 (by simp only [A.val]; omega) hn⟩
    · exact ⟨_,sound (q := q) checked3 (by simp only [A.val]; omega) hn⟩
    · exact ⟨_,sound (q := q) checked4 (by simp only [A.val]; omega) hn⟩
    · exact ⟨_,sound (q := q) checked5 (by simp only [A.val]; omega) hn⟩
  · have hs : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
        n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨
        n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,sound (q := 0) case3 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case4 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case5 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case6 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case7 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case8 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case9 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case10 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case11 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case12 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case13 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case14 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case15 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case16 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case17 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case18 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case19 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case20 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case21 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case22 (by decide) hn⟩
    · exact ⟨_,sound (q := 0) case23 (by decide) hn⟩

theorem main : conjecture := by
  intro n hn
  obtain ⟨L,hL,_⟩ := solution n hn
  exact ⟨L,hL⟩

theorem classification (n : ℕ) (hn : 0 < n) :
    (∃ L, Extended (4*n) L) ↔ 3 ≤ n := by
  constructor
  · rintro ⟨L,h⟩
    exact exceptions hn h
  · intro h
    obtain ⟨L,hL⟩ := main n h
    exact ⟨L,hL.1⟩

end Cycles
