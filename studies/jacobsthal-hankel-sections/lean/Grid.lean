import Square
open Finset Polynomial
noncomputable section
namespace Jacob

def M (i j : ℕ) : ℚ :=
    delta i j + (if 3 ≤ i then M (i-3) j else 0) +
      3*(if 0 < i ∧ 0 < j then M (i-1) (j-1) else 0) +
      (if 3 ≤ j then M i (j-3) else 0)
termination_by i+j

theorem horizontal (i j d : ℕ) :
    pad M (i-d) j = if d ≤ i then M (i-d) j else 0 := by
  split
  · rename_i h
    rw [←Int.ofNat_sub h,pad_nonneg]
  · exact pad_neg _ (by omega)

theorem vertical (i j d : ℕ) :
    pad M i (j-d) = if d ≤ j then M i (j-d) else 0 := by
  split
  · rename_i h
    rw [←Int.ofNat_sub h,pad_nonneg]
  · exact pad_neg _ (by omega)

theorem diagonal (i j : ℕ) :
    pad M (i-1) (j-1) = if 0 < i ∧ 0 < j then M (i-1) (j-1) else 0 := by
  split
  · rename_i h
    rw [←Int.ofNat_one,←Int.ofNat_sub h.1,←Int.ofNat_sub h.2,pad_nonneg]
  · exact pad_neg _ (by omega)

theorem represents : Expansion M := by
  intro i j
  unfold denom
  by_cases h : i<0 ∨ j<0
  · rw [pad_neg _ h,pad_neg _ (by omega),pad_neg _ (by omega),pad_neg _ (by omega)]
    simp [delta,show ¬(i=0 ∧ j=0) by omega]
  obtain ⟨u,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
  obtain ⟨v,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j by omega)
  rw [pad_nonneg,diagonal,show (3:ℤ) = ↑(3:ℕ) by rfl,horizontal,vertical,M]
  ring

theorem unique (f g : Grid) (hf : ∀ i j, i<0 ∨ j<0 → f i j=0)
    (hg : ∀ i j, i<0 ∨ j<0 → g i j=0)
    (h : ∀ i j, denom f i j = denom g i j) (i j : ℤ) : f i j = g i j := by
  by_cases e : i<0 ∨ j<0
  · rw [hf _ _ e,hg _ _ e]
  have hi := h i j
  unfold denom at hi
  rw [unique f g hf hg h (i-3) j,unique f g hf hg h (i-1) (j-1),
    unique f g hf hg h i (j-3)] at hi
  linarith
termination_by i.toNat+j.toNat + (if i<0 ∨ j<0 then 0 else 1)
decreasing_by all_goals split <;> omega

theorem projection (u : ℕ → ℕ → ℚ) (h : Expansion u) (i j : ℤ) :
    pad u i j - pad u (i-1) (j-1) = masked i j := by
  apply unique (fun i j => pad u i j - pad u (i-1) (j-1)) masked _ _ _ i j
  · intro x y he
    rw [pad_neg _ he,pad_neg _ (by omega),sub_zero]
  · intro x y he
    simp [masked,pad_neg _ he]
  · intro x y
    rw [maskedDen,← h,← h]
    simp only [denom,show x-3-1=x-1-3 by omega,show y-3-1=y-1-3 by omega]
    ring

theorem offset (u : ℕ → ℕ → ℚ) (h : Expansion u) (n : ℕ) : u (n+3) n=part n := by
  induction n with
  | zero =>
    have q := projection u h 3 0
    norm_num [masked,pad] at q
    simpa [part] using q
  | succ n ih =>
    have q := projection u h (↑(n+1+3 : ℕ)) (↑(n+1 : ℕ))
    rw [masked,ite_eq_left (by omega),show (↑(n+1+3 : ℕ):ℤ)-1 = ↑(n+3:ℕ) by omega,
      show (↑(n+1 : ℕ):ℤ)-1= ↑n by omega, pad_nonneg,pad_nonneg,pad_nonneg,ih] at q
    rw [part,sum_range_succ,←part]
    linarith

end Jacob
