import CylWords

/-!
# Coefficientwise extrema of the periodic profile product

The declarations here express the inequalities directly for binary
supports in one period. Theorems on equality, inversion and sharpness
are formulated using the equivalent profile representation.
-/

namespace Cylinder
open Finset PowerSeries
noncomputable section

def wordSpectrum (N : ℕ) (W : Finset ℕ) (d : ℕ) : ℕ :=
  if d = N then 1 else cross N W d

def wordCount (N : ℕ) (W : Finset ℕ) (n : ℕ) : ℤ :=
  coeff n (euler N n (wordSpectrum N W))

variable {k h : ℕ}

theorem word_counts (A : Profile k h) (W : Finset ℕ)
    (he : ∀ d < k+h, spectrum A d = cross (k+h) W d) (n : ℕ) :
    wordCount (k+h) W n = count A n := by
  have hs (d : ℕ) (hd : d ≤ k+h) : wordSpectrum (k+h) W d = spectrum A d := by
    rcases eq_or_lt_of_le hd with rfl | hl
    · simp [wordSpectrum,spectrum]
    rw [wordSpectrum, ite_eq_right hl.ne, he d hl]
  rw [wordCount, count, euler_congr n hs]

theorem word_extrema (hk : 0 < k) (hh : 0 < h)
    (W : Finset ℕ) (hw : W ⊆ range (k+h)) (hc : W.card = k) (n : ℕ) :
    count (clump hk h) n ≤ wordCount (k+h) W n ∧
    wordCount (k+h) W n ≤ count (regular hk h) n := by
  obtain ⟨P,hp⟩ := word_realization hk W hw hc
  rw [word_counts P W hp]
  exact extremes P hk hh n

/-- The seven-site example of Borodin, section 5, page 40. -/
theorem source_example :
    (List.range 8).map (wordSpectrum 7 {0,2,5}) = [0,3,1,2,2,1,3,1] := by decide

end
end Cylinder
