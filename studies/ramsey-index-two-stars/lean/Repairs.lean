import Exceptions
import Layout

/-! Explicit two-star repairs at the three small lengths.
The largest bin is A, its same-color partner is B, and C ≤ D. -/
namespace Galaxy

theorem special4 {a b c d : ℕ} 
    (p : Bad4 b c d a ∨ Bad4 c b d a ∨ Bad4 c d b a) : Fits 4 a b c d := by
  have q : (a = 8 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
      (a = 6 ∧ b = 1 ∧ c = 2 ∧ d = 2) ∨
      (a = 6 ∧ b = 2 ∧ c = 1 ∧ d = 2) ∨
      (a = 5 ∧ b = 2 ∧ c = 2 ∧ d = 2) ∨
      (a = 3 ∧ b = 2 ∧ c = 3 ∧ d = 3) ∨
      (a = 3 ∧ b = 3 ∧ c = 2 ∧ d = 3) := by
    unfold Bad4 at p
    rcases p with p|p|p <;> rcases p with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide
  rcases q with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨_,_,
      (Layout.AB (u := 3) (v := 1)
      (Layout.AB (u := 3) (v := 0)
      (Layout.AB (u := 2) (v := 0)
      (Layout.CD (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 0) (c := 0) (d := 1)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.CD (u := 2) (v := 2)
      (Layout.AB (u := 2) (v := 1)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 1) (b := 0) (c := 0) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.AB (u := 3) (v := 1)
      (Layout.DC (u := 2) (v := 1)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 1) (c := 0) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.CD (u := 2) (v := 2)
      (Layout.AB (u := 2) (v := 1)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 1) (c := 0) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.DC (u := 3) (v := 1)
      (Layout.AB (u := 2) (v := 1)
      (Layout.CD (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 1) (c := 0) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.DC (u := 3) (v := 1)
      (Layout.BA (u := 3) (v := 0)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 0) (c := 1) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩

theorem special5 {a b c d : ℕ} 
    (p : Bad5 b c d a ∨ Bad5 c b d a ∨ Bad5 c d b a) : Fits 5 a b c d := by
  have q : (a = 13 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
      (a = 11 ∧ b = 1 ∧ c = 2 ∧ d = 2) ∨
      (a = 11 ∧ b = 2 ∧ c = 1 ∧ d = 2) ∨
      (a = 10 ∧ b = 2 ∧ c = 2 ∧ d = 2) ∨
      (a = 6 ∧ b = 2 ∧ c = 2 ∧ d = 6) ∨
      (a = 6 ∧ b = 6 ∧ c = 2 ∧ d = 2) ∨
      (a = 8 ∧ b = 2 ∧ c = 3 ∧ d = 3) ∨
      (a = 8 ∧ b = 3 ∧ c = 2 ∧ d = 3) ∨
      (a = 7 ∧ b = 3 ∧ c = 3 ∧ d = 3) ∨
      (a = 4 ∧ b = 4 ∧ c = 4 ∧ d = 4) := by
    unfold Bad5 at p
    rcases p with p|p|p <;> rcases p with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide
  rcases q with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨_,_,
      (Layout.AB (u := 4) (v := 1)
      (Layout.AB (u := 4) (v := 0)
      (Layout.AB (u := 3) (v := 0)
      (Layout.AB (u := 2) (v := 0)
      (Layout.CD (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 0) (c := 0) (d := 1)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.AB (u := 4) (v := 1)
      (Layout.AB (u := 4) (v := 0)
      (Layout.AB (u := 3) (v := 0)
      (Layout.DC (u := 2) (v := 0)
      (Layout.CD (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 0) (c := 1) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.AB (u := 4) (v := 1)
      (Layout.AB (u := 3) (v := 1)
      (Layout.DC (u := 2) (v := 1)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 1) (b := 0) (c := 0) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.AB (u := 4) (v := 1)
      (Layout.AB (u := 3) (v := 1)
      (Layout.CD (u := 2) (v := 1)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 0) (c := 0) (d := 1)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.DC (u := 3) (v := 2)
      (Layout.AB (u := 3) (v := 1)
      (Layout.DC (u := 3) (v := 0)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 1) (c := 0) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.BA (u := 3) (v := 2)
      (Layout.CD (u := 2) (v := 2)
      (Layout.BA (u := 2) (v := 1)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 1) (c := 0) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.CD (u := 3) (v := 2)
      (Layout.AB (u := 3) (v := 1)
      (Layout.AB (u := 2) (v := 1)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 0) (c := 0) (d := 1)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.DC (u := 3) (v := 2)
      (Layout.BA (u := 3) (v := 1)
      (Layout.AB (u := 3) (v := 0)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 1) (b := 0) (c := 0) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.CD (u := 3) (v := 2)
      (Layout.BA (u := 3) (v := 1)
      (Layout.AB (u := 3) (v := 0)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 0) (c := 0) (d := 1)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.DC (u := 4) (v := 1)
      (Layout.BA (u := 4) (v := 0)
      (Layout.CD (u := 3) (v := 0)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 1) (b := 0) (c := 0) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩

theorem special6 {a b c d : ℕ} 
    (p : Bad6 b c d a ∨ Bad6 c b d a ∨ Bad6 c d b a) : Fits 6 a b c d := by
  have q : (a = 19 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
      (a = 17 ∧ b = 1 ∧ c = 2 ∧ d = 2) ∨
      (a = 17 ∧ b = 2 ∧ c = 1 ∧ d = 2) ∨
      (a = 16 ∧ b = 2 ∧ c = 2 ∧ d = 2) ∨
      (a = 14 ∧ b = 2 ∧ c = 3 ∧ d = 3) ∨
      (a = 14 ∧ b = 3 ∧ c = 2 ∧ d = 3) ∨
      (a = 13 ∧ b = 3 ∧ c = 3 ∧ d = 3) ∨
      (a = 8 ∧ b = 3 ∧ c = 3 ∧ d = 8) ∨
      (a = 8 ∧ b = 8 ∧ c = 3 ∧ d = 3) ∨
      (a = 10 ∧ b = 4 ∧ c = 4 ∧ d = 4) := by
    unfold Bad6 at p
    rcases p with p|p|p <;> rcases p with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;> decide
  rcases q with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨_,_,
      (Layout.AB (u := 5) (v := 1)
      (Layout.AB (u := 5) (v := 0)
      (Layout.AB (u := 4) (v := 0)
      (Layout.AB (u := 3) (v := 0)
      (Layout.AB (u := 2) (v := 0)
      (Layout.CD (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 0) (c := 0) (d := 1)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.AB (u := 5) (v := 1)
      (Layout.AB (u := 5) (v := 0)
      (Layout.AB (u := 4) (v := 0)
      (Layout.AB (u := 3) (v := 0)
      (Layout.DC (u := 2) (v := 0)
      (Layout.CD (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 0) (c := 1) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.AB (u := 5) (v := 1)
      (Layout.AB (u := 4) (v := 1)
      (Layout.AB (u := 4) (v := 0)
      (Layout.AB (u := 3) (v := 0)
      (Layout.DC (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 0) (c := 1) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.AB (u := 5) (v := 1)
      (Layout.AB (u := 4) (v := 1)
      (Layout.AB (u := 4) (v := 0)
      (Layout.AB (u := 3) (v := 0)
      (Layout.DC (u := 2) (v := 0)
      (Layout.CD (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 0) (c := 1) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.AB (u := 5) (v := 1)
      (Layout.AB (u := 4) (v := 1)
      (Layout.DC (u := 3) (v := 1)
      (Layout.AB (u := 3) (v := 0)
      (Layout.CD (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 1) (b := 0) (c := 0) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.AB (u := 4) (v := 2)
      (Layout.DC (u := 3) (v := 2)
      (Layout.AB (u := 3) (v := 1)
      (Layout.AB (u := 3) (v := 0)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 1) (b := 0) (c := 0) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.CD (u := 3) (v := 3)
      (Layout.AB (u := 3) (v := 2)
      (Layout.AB (u := 3) (v := 1)
      (Layout.AB (u := 3) (v := 0)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 1) (b := 0) (c := 0) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.DC (u := 4) (v := 2)
      (Layout.DC (u := 4) (v := 1)
      (Layout.BA (u := 3) (v := 1)
      (Layout.AB (u := 3) (v := 0)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 1) (b := 0) (c := 0) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.CD (u := 3) (v := 3)
      (Layout.BA (u := 3) (v := 2)
      (Layout.BA (u := 3) (v := 1)
      (Layout.AB (u := 2) (v := 1)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 0) (b := 1) (c := 0) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩
  · exact ⟨_,_,
      (Layout.BA (u := 4) (v := 2)
      (Layout.DC (u := 4) (v := 1)
      (Layout.AB (u := 4) (v := 0)
      (Layout.CD (u := 3) (v := 0)
      (Layout.AB (u := 2) (v := 0)
      (Layout.AB (u := 1) (v := 0)
      (Layout.zero (a := 1) (b := 0) (c := 0) (d := 0)) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl) (by decide) (by decide) rfl)⟩

end Galaxy
