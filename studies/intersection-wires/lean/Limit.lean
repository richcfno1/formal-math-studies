import Bound
import Transfer

/-! # Integer upper bounds on both dimensions jointly -/

namespace Wire

def d : Fin 3 → ℕ := ![2,2,3]

theorem degree : ∀ i : Fin 3, Fintype.card {e : Fin 7 // a e = i} = d i ∧
    Fintype.card {e : Fin 7 // b e = i} = d i := by
  decide +kernel

theorem degree_square : ∀ i : Fin 3 × Fin 3,
    Fintype.card {e : Fin 7 × Fin 7 // (square edges).first e = i} = d i.1 * d i.2 ∧
    Fintype.card {e : Fin 7 × Fin 7 // (square edges).second e = i} = d i.1 * d i.2 := by
  decide +kernel

def cap (n : ℕ) := 2 * min n 2 + min n 3

def cap₂ (n : ℕ) := 4 * min n 4 + 4 * min n 6 + min n 9

theorem cap_sum (n : ℕ) : (∑ i : Fin 3, min n (d i)) = cap n := by
  simp [Fin.sum_univ_succ, d, cap]
  omega

theorem cap₂_sum (n : ℕ) :
    (∑ i : Fin 3 × Fin 3, min n (d i.1 * d i.2)) = cap₂ n := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, d, cap₂]
  omega

theorem necessary {p q} (h : Extracts edges p q) :
    p*q ≤ cap q ∧ p*q ≤ cap p := by
  obtain ⟨A,B,C,h⟩ := h
  have hl := wire_bound a b A B C h
  have hr := wire_bound_right a b A B C h
  simp only [Fintype.card_fin, (degree _).1, (degree _).2, cap_sum] at hl hr
  exact ⟨hl, hr⟩

theorem necessary_square {p q} (h : Extracts (square edges) p q) :
    p*q ≤ cap₂ q ∧ p*q ≤ cap₂ p := by
  obtain ⟨A,B,C,h⟩ := h
  have hl := wire_bound (square edges).first (square edges).second A B C h
  have hr := wire_bound_right (square edges).first (square edges).second A B C h
  simp only [Fintype.card_fin, (degree_square _).1, (degree_square _).2,
    cap₂_sum] at hl hr
  exact ⟨hl, hr⟩

def allowed (p q : ℕ) : Prop :=
  (p ≤ 2 ∧ q ≤ 3) ∨ (p ≤ 3 ∧ q ≤ 2)

def allowed₂ (p q : ℕ) : Prop :=
  (p ≤ 6 ∧ q ≤ 7) ∨ (p ≤ 7 ∧ q ≤ 6) ∨ (p ≤ 8 ∧ q ≤ 5) ∨
  (p ≤ 5 ∧ q ≤ 8) ∨ (p ≤ 9 ∧ q ≤ 4) ∨ (p ≤ 4 ∧ q ≤ 9)

theorem positive_limit {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Extracts edges p q) : allowed p q ∧ p*q ≤ 6 := by
  have ⟨hr,hl⟩ := necessary h
  have ph : p ≤ 3 := Nat.le_of_mul_le_mul_right (hr.trans (by unfold cap; omega)) hq
  have qh : q ≤ 3 := Nat.le_of_mul_le_mul_left (hl.trans (by unfold cap; omega)) hp
  have chk : ∀ x y : Fin 4, x.val*y.val ≤ cap y.val →
      allowed x.val y.val ∧ x.val*y.val ≤ 6 := by
    unfold allowed
    decide +kernel
  exact chk ⟨p,by omega⟩ ⟨q,by omega⟩ hr

theorem positive_limit₂ {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : Extracts (square edges) p q) : allowed₂ p q ∧ p*q ≤ 42 := by
  have ⟨hr,hl⟩ := necessary_square h
  have ph : p ≤ 9 := Nat.le_of_mul_le_mul_right (hr.trans (by unfold cap₂; omega)) hq
  have qh : q ≤ 9 := Nat.le_of_mul_le_mul_left (hl.trans (by unfold cap₂; omega)) hp
  have chk : ∀ x y : Fin 10, x.val*y.val ≤ cap₂ y.val → x.val*y.val ≤ cap₂ x.val →
      allowed₂ x.val y.val ∧ x.val*y.val ≤ 42 := by
    unfold allowed₂
    decide +kernel
  exact chk ⟨p,by omega⟩ ⟨q,by omega⟩ hr hl

end Wire
