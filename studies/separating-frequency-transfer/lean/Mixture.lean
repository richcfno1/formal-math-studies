import Padding
import Permuted

namespace Slope
open Finset
variable {α : Type} {a h : ℕ}

theorem pad_mass {C : Fin a → Fam α} (sz : ∀ i, (C i).card = h) (b : ℕ) :
    ∑ i, mass (pads b C i) = (a : ℝ) * Real.log h := by
  simp [Fintype.sum_sum_type, pads, mass, sz]

theorem buffer_mass {B : Fam α} {C : Fin a → Fam α}
    (sub : ∀ i, C i ⊆ B) (ne : ∀ i, (C i).Nonempty) (b : ℕ) :
    ∑ i, ∑ j, mass (buffer b B C i j) ≤ (a : ℝ) * (a * Real.log B.card) := by
  have aux (i j : Fin a) : mass (if i = j then C i else B) ≤ Real.log B.card := by
    split
    · exact Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr (ne i)))
        (Nat.cast_le.mpr (card_le_card (sub i)))
    exact le_rfl
  have bd := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ)
    (fun j _ => aux i j))
  simpa [Fintype.sum_sum_type, buffer, mass] using bd

variable [DecidableEq α] [Fintype α] [Nonempty α]

/-- Any list of equally large intersection-closed subfamilies of one parent
obeys a bound on the smallest average column frequency. -/
theorem mixture {B : Fam α} {q : ℝ} (cap : Cap q) (hq : 0 ≤ q)
    (ic : IC B) (zero : ∅ ∈ B) (hh : 2 ≤ h) (C : Fin a → Fam α)
    (sub : ∀ i, C i ⊆ B) (self : ∀ i, IC (C i)) (sz : ∀ i, (C i).card = h)
    (b : ℕ) (ha : 0 < a)
    (gap : (a : ℝ) * Real.log B.card < ((a : ℝ) + b) * Real.log h) :
    ∃ x : α, (∑ i, (degree (C i) x : ℝ)) ≤ q * ((a : ℝ) + b) * h := by
  let _ : NeZero a := ⟨ha.ne'⟩
  have ne (i) : (C i).Nonempty := card_pos.mp (by rw [sz]; omega)
  have bn : B.Nonempty := ⟨_,zero⟩
  have v (i) : (pads b C i).Nonempty := by
    cases i
    · exact ne _
    exact singleton_nonempty _
  have w (i k) : (buffer b B C i k).Nonempty := by
    cases i <;> cases k <;> simp only [buffer]
    · split
      · exact ne _
      exact bn
    all_goals exact singleton_nonempty _
  have s (i) : pads b C i ⊆ B := by
    cases i
    · exact sub _
    exact singleton_subset_iff.mpr zero
  have e (i k) : buffer b B C i k ⊆ B := by
    cases i <;> cases k <;> simp only [buffer]
    · split
      · exact sub _
      exact Subset.rfl
    all_goals exact singleton_subset_iff.mpr zero
  have cl (i) : IC (pads b C i) := by
    cases i
    · exact self _
    simp [IC, pads]
  have hp : 0 < ∑ i, mass (pads b C i) := by
    rw [pad_mass sz]
    exact mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (show 1 < h by omega)))
  have lt : ∑ i, ∑ j, mass (buffer b B C i j) <
      (Fintype.card (Fin a ⊕ Fin b) : ℝ) * ∑ i, mass (pads b C i) := by
    rw [pad_mass sz, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add]
    apply (buffer_mass sub ne b).trans_lt
    rw [mul_left_comm ((a : ℝ) + b)]
    exact mul_lt_mul_of_pos_left gap (by positivity)
  obtain ⟨x, hx⟩ := permuted cap hq B (pads b C) (buffer b B C)
    v w s e cl (pads_meet ic sub) (pads_absorb ic C)
    (fun i => by cases i <;> simp [buffer, pads]) hp lt
  rw [pads_sum sz, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add] at hx
  exact ⟨x, (div_le_iff₀ (by exact_mod_cast (show 0 < h by omega))).mp hx⟩

end Slope
