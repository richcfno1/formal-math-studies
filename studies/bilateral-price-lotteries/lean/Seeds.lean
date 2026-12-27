import Obstructions

/-! With m equally likely random seeds, equally spaced interior prices
are minimax. The unrestricted optimization over the seed law comes later. -/

namespace Trade
open Finset
noncomputable section

variable {m n i j k : ℕ} {p q : ℕ → ℝ} {R : ℝ}

def evenGrid (m i : ℕ) := (i : ℝ) / m

theorem even_grid (hm : 0 < m) : Grid m (evenGrid m) := by
  refine ⟨by simp [evenGrid],div_self (Nat.cast_pos.mpr hm).ne',?_⟩
  intro i j hij _
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _)

theorem atom (m i : ℕ) : evenGrid m (i+1) - evenGrid m i = 1 / m := by
  rw [evenGrid,evenGrid,← sub_div,Nat.cast_add_one,add_sub_cancel_left]

def seedValue (m : ℕ) : ℝ :=
  ((↑((m+1)/2) : ℝ) * (↑((m+1)-(m+1)/2) : ℝ)) / (m * (m+1 : ℝ))

theorem center_max (k n : ℕ) :
    k * (n-k) ≤ (n/2)*(n-n/2) := by
  rcases le_total k (n/2) with hk | hk
  · have he : k + n/2 ≤ n := by omega
    rw [Nat.mul_sub, Nat.mul_sub]
    have hx : k * n + (n/2)*(n/2) ≤ (n/2)*n + k*k := by
      nlinarith [Nat.mul_le_mul hk he]
    omega
  by_cases hp : k = n/2
  · rw [hp]
  have he : n ≤ k+n/2 := by omega
  rw [Nat.mul_sub, Nat.mul_sub]
  have hx : k * n + (n/2)*(n/2) ≤ (n/2)*n + k*k := by
    nlinarith [Nat.mul_le_mul hk he]
  omega

theorem seed_cap (hm : 0 < m) :
    Cap m (evenGrid (m+1)) (evenGrid m) (seedValue m) := by
  apply Cuts.cap _ (even_grid (by omega)) (even_grid hm)
  intro i j hij hj
  have h : (evenGrid (m+1) j - evenGrid (m+1) i) * miss (evenGrid m) i j =
      (↑(j-i) : ℝ) * (↑(m+1-(j-i)) : ℝ) / (m * (m+1 : ℝ)) := by
    rw [miss,Nat.cast_sub (show j-i ≤ m+1 by omega),Nat.cast_sub hij.le]
    simp only [evenGrid,Nat.cast_add_one,Nat.cast_sub (show 1 ≤ j by omega)]
    field_simp
    ring
  rw [h,seedValue]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast center_max (j-i) (m+1)

theorem price_interval (hm : 0 < m) (hp : Grid (m+1) p) (h : Cap m p (evenGrid m) R)
    (hi : 1 ≤ i) (him : i ≤ m) :
    1 - R*m/i ≤ p i ∧ p i ≤ R*m / (m+1-i : ℝ) := by
  have c := h.cuts hp (even_grid hm)
  have h1 := c 0 i hi (by omega)
  have h2 := c i (m+1) (by omega) le_rfl
  simp only [miss,hp.zero,hp.one,evenGrid,Nat.add_sub_cancel,Nat.cast_zero,zero_div,
    sub_zero,add_zero,Nat.cast_sub hi,Nat.cast_one,div_self (Nat.cast_pos.mpr hm :
    (0:ℝ) < m).ne',sub_self,zero_add] at h1 h2
  have hi' : (i : ℝ) ≤ m := by exact_mod_cast him
  constructor
  · rw [sub_le_comm,le_div_iff₀ (by positivity)]
    field_simp at h2
    linarith
  rw [le_div_iff₀ (by linarith : 0 < (m+1-i : ℝ))]
  field_simp at h1
  linarith

theorem seed_lower (hm : 0 < m) (h : Design m (evenGrid m) R) : seedValue m ≤ R := by
  obtain ⟨p,hp,h⟩ := h
  let i := (m+1)/2
  have hi : 1 ≤ i := by unfold i; omega
  have him : i ≤ m := by unfold i; omega
  have he := price_interval hm hp h hi him
  have hi' : (i : ℝ) ≤ m := by exact_mod_cast him
  have hp' : 0 < (m+1-i : ℝ) := by linarith
  have hi0 : (0:ℝ) < i := by positivity
  have h1 := he.1.trans he.2
  field_simp at h1
  rw [seedValue,Nat.cast_sub (show (m+1)/2 ≤ m+1 by omega),Nat.cast_add_one,
    div_le_iff₀ (by positivity)]
  change (i : ℝ) * (m+1-i : ℝ) ≤ _
  linarith only [h1]

theorem seed_optimal (hm : 0 < m) :
    IsLeast {R | Design m (evenGrid m) R} (seedValue m) ∧
    value m (evenGrid m) = seedValue m ∧
    Cap m (evenGrid (m+1)) (evenGrid m) (seedValue m) := by
  have he : IsLeast {R | Design m (evenGrid m) R} (seedValue m) :=
    ⟨⟨_,even_grid (by omega),seed_cap hm⟩, fun _ h => seed_lower hm h⟩
  exact ⟨he,(optimum (even_grid hm)).1.unique he,seed_cap hm⟩

theorem middle_price (hm : 0 < m) (hp : Grid (m+1) p) (h : Cap m p (evenGrid m) R)
    (hi : i = (m+1)/2 ∨ i = (m+1)-(m+1)/2) :
    |p i - evenGrid (m+1) i| ≤ (R - seedValue m) * m /
      (↑((m+1)/2) : ℝ) := by
  have h1 : 1 ≤ i := by omega
  have h2 : i ≤ m := by omega
  have h3 : 0 < (m+1)/2 := by omega
  obtain ⟨lo,up⟩ := price_interval hm hp h h1 h2
  have hle : (i:ℝ) ≤ m := by exact_mod_cast h2
  have hs : (0:ℝ) < m+1-i := by linarith
  have e : seedValue m = i * (m+1-i : ℝ) / (m * (m+1 : ℝ)) := by
    rw [seedValue,Nat.cast_sub (show (m+1)/2 ≤ m+1 by omega),Nat.cast_add_one]
    rcases hi with hh | hh
    · rw [hh]
    rw [hh,Nat.cast_sub (show (m+1)/2 ≤ m+1 by omega),Nat.cast_add_one]
    ring
  have ha : 0 ≤ (R-seedValue m) * m := mul_nonneg
    (sub_nonneg.mpr (seed_lower hm ⟨p,hp,h⟩)) (Nat.cast_nonneg _)
  have hh : (↑((m+1)/2) : ℝ) ≤ i := by exact_mod_cast (show (m+1)/2 ≤ i by omega)
  have ht : (↑((m+1)/2) : ℝ) ≤ (m+1-i : ℝ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show (m+1)/2+i ≤ m+1 by omega)
  rw [evenGrid,Nat.cast_add_one,abs_le]
  constructor
  · apply le_trans (neg_le_neg (div_le_div_of_nonneg_left ha (by positivity) hh))
    rw [e]
    field_simp at lo ⊢
    nlinarith [mul_le_mul_of_nonneg_right lo (show (0:ℝ) ≤ m+1 by positivity)]
  apply le_trans _ (div_le_div_of_nonneg_left ha (by positivity) ht)
  rw [e]
  field_simp at up ⊢
  nlinarith [mul_le_mul_of_nonneg_right up (show (0:ℝ) ≤ m+1 by positivity)]

end
end Trade
