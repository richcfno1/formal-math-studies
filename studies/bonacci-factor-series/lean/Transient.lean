import Criterion

/-! Degree bounds for the uniform denominator and for the reduced denominator. -/

namespace Bonacci

theorem uniform_bound {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ []) :
    Bound (power (D k) (height k b + 1) ⊛ counts k b) (ceilingLetter b + 2*k-2) := by
  obtain ⟨hl, he, hm⟩ := normal_form hk hb
  have hle : height k b * k ≤ ceilingLetter b := by
    have h := Nat.mod_add_div (floorLetter b) k
    rw [height, Nat.mul_comm]
    have := (ceiling_spec hb).2 _ (floor_spec hb).1
    omega
  cases hj : height k b with
  | zero =>
    rw [power, power, conv_unit]
    obtain ⟨x, hx, ht⟩ := hl
    rw [hj, raised_zero] at he
    rw [he] at hx
    rw [count_low hx ht]
    exact fun n hn => defect_bound hk (ceiling_spec hb).2 n (by omega)
  | succ j =>
    have ht := tower_formula hk hl j
    rw [hj] at he hle hm
    rw [tower, he] at ht
    rw [ht]
    rw [Nat.succ_mul] at hle hm
    exact fun n hn => bound_delay (numerator_bound hk hm) (j*k) n (by omega)

def allowance (k : Nat) (b : Word) : Nat :=
  if height k b = 0 ∨ floorLetter b % k ≠ 0 ∨ test k (base k b) = false
  then k-1 else 2*k-2

theorem bounded_top {k : Nat} (hk : 2 ≤ k) {b : Word} (hb : b ≠ []) (ha : Appears k b) :
    Bound (power (D k) (exponent k b) ⊛ counts k b) (ceilingLetter b + allowance k b) := by
  obtain ⟨hl, he, hm⟩ := normal_form hk hb
  have hn := low_ne hl
  have hdiv : floorLetter b % k + height k b * k = floorLetter b := by
    rw [height, Nat.mul_comm, Nat.mod_add_div]
  have hle : height k b * k ≤ ceilingLetter b := by
    have := (ceiling_spec hb).2 _ (floor_spec hb).1
    omega
  by_cases ht : test k (base k b) = false
  · have hn' : ¬ Appears k (base k b) := by
      intro h
      have := (test_correct hk hn).mpr h
      simp [ht] at this
    have hex : exponent k b = height k b := by simp [exponent, ht]
    have hg := (classification hk hb ha).1
    rw [hex] at hg ⊢
    rw [allowance, ite_eq_left (Or.inr (Or.inr ht))]
    cases hj : height k b with
    | zero => omega
    | succ j =>
      have hf := reduced_formula hk hn hn' j
      rw [hj] at he hle hm
      rw [tower, he] at hf
      rw [hf]
      rw [Nat.succ_mul] at hm hle
      have hl' : ∀ x ∈ lift k (base k b), x ≤ ceilingLetter b - (j*k+k) + k := by
        intro x hx
        obtain ⟨a, h', h''⟩ := lift_mem.mp hx
        have := hm a h'
        omega
      exact fun n h => bound_delay (defect_bound hk hl') (j*k) n (by omega)
  have hex : exponent k b = height k b + 1 := by
    cases h : test k (base k b) with
    | false => exact False.elim (ht h)
    | true => simp [exponent, h]
  rw [hex]
  by_cases hj : height k b = 0
  · rw [allowance, ite_eq_left (Or.inl hj), hj, power, power, conv_unit]
    obtain ⟨x, hx, h'⟩ := hl
    rw [hj, raised_zero] at he
    rw [he] at hx
    rw [count_low hx h']
    exact fun n h => defect_bound hk (ceiling_spec hb).2 n (by omega)
  by_cases hr : floorLetter b % k = 0
  · have hw := uniform_bound hk hb
    rw [allowance, ite_eq_right (by simp [hj, hr, ht])]
    exact fun n h => hw n (by omega)
  have hp : ∀ x ∈ base k b, 0 < x := by
    intro x hx
    obtain ⟨a, h', hd⟩ := List.mem_map.mp hx
    have hsub : a-height k b*k = x := hd
    have := (floor_spec hb).2 a h'
    omega
  rw [allowance, ite_eq_left (Or.inr (Or.inl hr))]
  cases hs : height k b with
  | zero => omega
  | succ j =>
    have hf := tower_formula hk hl j
    rw [hs] at he hm hle
    rw [tower, he] at hf
    rw [hf]
    have hnum : numerator k (base k b) = delay k (defect k (base k b)) := by
      have hz : defect k (lift k (base k b)) = scale 0 (defect k b) := by
        have hi : ∀ x ∈ lift k (base k b), k < x := by
          intro x hx
          obtain ⟨a, h', h''⟩ := lift_mem.mp hx
          have := hp a h'
          omega
        funext n
        simp [defect_high hk (lift_ne k hn) hi, scale]
      rw [numerator, hz, conv_comm, conv_scale]
      funext n
      simp [plus, scale]
    rw [hnum, ← delay_add]
    rw [Nat.succ_mul] at hm hle
    exact fun n h => bound_delay (defect_bound hk hm) (j*k+k) n (by omega)

end Bonacci
