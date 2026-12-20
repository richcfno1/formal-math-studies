import Slices

namespace Reversal

/-- If the source contains a square then its coded square, trimmed to
the required gap, realizes the formula. -/
theorem converse (L : Layout) {u : ℕ → Fin 3} {k : ℕ} (e : width L = k+3)
    (h : ¬ Occurs (code L u) k) : SquareFree u := by
  intro i q hq g
  have bound := Nat.mul_le_mul_left (width L) hq
  rw [Nat.mul_one] at bound
  apply h
  apply occurrence_of_copy (x := width L*i) (m := width L*q-k) (by omega)
  intro j lo hi
  obtain ⟨a,t,et,ht⟩ : ∃ a t : ℕ, j-width L*i=t+width L*a ∧ t < width L :=
    ⟨_,_,(Nat.mod_add_div (j-width L*i) (width L)).symm,Nat.mod_lt _ (pos L)⟩
  have ha : a < q := by
    by_contra! bad
    have := Nat.mul_le_mul_left (width L) bad
    omega
  rw [show j+(width L*q-k+k) = t+width L*(i+q+a) by rw [Nat.mul_add,Nat.mul_add]; omega,
      show j = t+width L*(i+a) by rw [Nat.mul_add]; omega,
      at_block L u _ ht,at_block L u _ ht,g a ha]

theorem characterization (L : Layout) (u : ℕ → Fin 3) {k : ℕ} (e : width L = k+3) :
    ¬ Occurs (code L u) k ↔ SquareFree u :=
  ⟨converse L e,fun hs => avoidance (mirror_impossible L u) (transfer L hs e)⟩

/-- For k = 3t+c the counts of length-three and length-four pieces
are respectively t+1-c and c. -/
def layout (k : ℕ) (hk : 3 ≤ k) : Layout :=
  ⟨k/3+1-k%3,k%3,by omega,by omega⟩

theorem layout_width (k : ℕ) (hk : 3 ≤ k) : width (layout k hk) = k+3 := by
  simp only [layout,width]
  omega

theorem ochem_iff (k : ℕ) (hk : 3 ≤ k) (u : ℕ → Fin 3) :
    ¬ Occurs (code (layout k hk) u) k ↔ SquareFree u :=
  characterization _ _ (layout_width k hk)

/-- The five-letter upper-bound conjecture from Section 3. -/
theorem family (k : ℕ) (hk : 3 ≤ k) : FiveAvoidable k :=
  ⟨code (layout k hk) ternary,(ochem_iff k hk ternary).mpr source⟩

end Reversal
