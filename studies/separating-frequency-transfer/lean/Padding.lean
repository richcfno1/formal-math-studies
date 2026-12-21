import PowerPool

namespace Slope
open Finset
variable {α : Type} [DecidableEq α] {a b h : ℕ}

def pads (b : ℕ) (C : Fin a → Fam α) : Fin a ⊕ Fin b → Fam α
  | .inl i => C i
  | .inr _ => {∅}

def buffer (b : ℕ) (B : Fam α) (C : Fin a → Fam α) :
    Fin a ⊕ Fin b → Fin a ⊕ Fin b → Fam α
  | .inl i, .inl k => if i = k then C i else B
  | _, _ => {∅}

theorem pads_meet {B : Fam α} (ic : IC B) {C : Fin a → Fam α}
    (sub : ∀ i, C i ⊆ B) (i k : Fin a ⊕ Fin b) (ne : i ≠ k) :
    Meets (pads b C i) (pads b C k) (buffer b B C i k) := by
  cases i <;> cases k <;> simp [buffer, Meets, pads] at ne ⊢
  simp only [ne, ↓reduceIte]
  exact fun _ ha _ hb => ic _ (sub _ ha) _ (sub _ hb)

theorem pads_absorb {B : Fam α} (ic : IC B) (C : Fin a → Fam α)
    (i k : Fin a ⊕ Fin b) (ne : i ≠ k) :
    Meets (buffer b B C i k) B (buffer b B C i k) := by
  cases i <;> cases k <;> simp [buffer, Meets] at ne ⊢
  simp only [ne, ↓reduceIte]
  exact ic

theorem pads_sum {C : Fin a → Fam α} (sz : ∀ i, (C i).card = h) (b : ℕ) (x : α) :
    ∑ i, freq (pads b C i) x = (∑ i, (degree (C i) x : ℝ)) / h := by
  have zero : freq ({∅} : Fam α) x = 0 := by simp [freq, degree]
  simp only [Fintype.sum_sum_type, pads, zero, sum_const_zero, add_zero]
  simp [freq, sz, div_eq_mul_inv, sum_mul]

end Slope
