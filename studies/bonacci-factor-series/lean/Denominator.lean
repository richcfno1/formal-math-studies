import Series

/-! The reciprocal multinacci polynomial, division and coefficient differences. -/

namespace Bonacci

def D (k : Nat) : Series := fun n => if n = 0 then 1 else if n < k then -1 else 0

theorem D_zero (k : Nat) : D k 0 = 1 := by simp [D]

theorem D_one : D 1 = unit := by
  funext n
  cases n <;> simp [D, unit]

theorem D_degree {k : Nat} (hk : 2 ≤ k) : Degree (D k) (k-1) := by
  constructor
  · intro n hn
    simp [D, show n ≠ 0 by omega, show ¬ n<k by omega]
  · simp [D, show k-1 ≠ 0 by omega, show k-1<k by omega]

theorem power_degree {k : Nat} (hk : 2 ≤ k) (s : Nat) :
    Degree (power (D k) s) (s*(k-1)) := by
  induction s with
  | zero =>
    simp only [Nat.zero_mul, power]
    exact ⟨fun n hn => by simp [unit, Nat.ne_of_gt hn], by simp [unit]⟩
  | succ s ih => rw [power, Nat.succ_mul]; exact degree_conv ih (D_degree hk)

theorem D_poly {k : Nat} (hk : 2 ≤ k) : Poly (D k) := ⟨k-1, (D_degree hk).1⟩

theorem D_tail {j : Nat} (hj : 0 < j) : tail (D (j+1)) = plus (D j) (scale (-2) unit) := by
  funext n
  cases n <;> simp [tail, D, plus, scale, unit, hj]

theorem D_next {j : Nat} (hj : 0 < j) :
    D (j+1) = plus (D j) (scale (-1) (delay j unit)) := by
  funext n
  by_cases hn : n < j
  · simp [D, plus, scale, delay, hn, show n<j+1 by omega]
  by_cases he : n = j
  · subst n
    simp [D, plus, scale, unit, delay, Nat.ne_of_gt hj]
  simp [D, plus, scale, unit, delay, hn, show ¬ n<j+1 by omega, show n-j ≠ 0 by omega]

theorem D_step {j : Nat} (hj : 0 < j) (f : Series) (n : Nat) :
    (D (j+1) ⊛ f) (n+1) = f (n+1) - 2*f n + (D j ⊛ f) n := by
  rw [conv_left, D_zero, D_tail hj, conv_plus, conv_scale, conv_unit]
  unfold plus scale
  omega

theorem D_diff {k : Nat} (hk : 2 ≤ k) (f : Series) (n : Nat) :
    (D k ⊛ f) (n+1) = f (n+1) - 2*f n + (D k ⊛ f) n + delay (k-1) f n := by
  cases k with
  | zero => omega
  | succ j =>
    have hj : 0 < j := by omega
    rw [D_step hj, D_next hj, conv_plus, conv_scale, conv_delay, conv_unit]
    simp only [plus, scale, Nat.add_sub_cancel]
    omega

/-- The unique series v with D v = q. -/
def quotient (k : Nat) (q : Series) : Series
  | 0 => q 0
  | n+1 =>
    2 * quotient k q n - (if n < k-1 then 0 else quotient k q (n-(k-1))) + q (n+1) - q n
termination_by n => n
decreasing_by all_goals omega

theorem D_div {k : Nat} (hk : 2 ≤ k) (q : Series) : D k ⊛ quotient k q = q := by
  funext n
  induction n with
  | zero => rw [conv_zero, D_zero, quotient, Int.one_mul]
  | succ n ih =>
    rw [D_diff hk, ih, quotient]
    unfold delay
    omega

theorem D_unique {k : Nat} (hk : 2 ≤ k) {f g : Series}
    (he : D k ⊛ f = D k ⊛ g) : f = g := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simpa [conv_zero, D_zero] using congrFun he 0
    | succ n =>
      have h := congrFun he (n+1)
      rw [D_diff hk, D_diff hk, he, ih n (by omega)] at h
      unfold delay at h
      rw [ih (n-(k-1)) (by omega)] at h
      omega

theorem D_clear {k : Nat} (hk : 2 ≤ k) {f : Series}
    (h : ∀ n, (D k ⊛ f) n = 0) : ∀ n, f n = 0 := by
  have he : D k ⊛ f = D k ⊛ scale 0 f := by
    rw [conv_comm (D k) (scale _ _), conv_scale]
    funext n
    simp [scale, h]
  exact fun n => by simpa [scale] using congrFun (D_unique hk he) n

theorem D_initial {k : Nat} (hk : 2 ≤ k) {f : Series} {m : Nat}
    (h : ∀ n, n < m → f n = 0) : ∀ n, n < m → (D k ⊛ f) n = 0 := by
  intro n hn
  induction n with
  | zero => rw [conv_zero, h 0 hn, Int.mul_zero]
  | succ n ih =>
    rw [D_diff hk, ih (by omega), h n (by omega), h (n+1) hn]
    simp [delay, h (n-(k-1)) (by omega)]

theorem D_initial_rev {k : Nat} (hk : 2 ≤ k) {f : Series} {m : Nat}
    (h : ∀ n, n < m → (D k ⊛ f) n = 0) : ∀ n, n < m → f n = 0 := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simpa [conv_zero, D_zero] using h 0 hn
    | succ n =>
      have ht := h (n+1) hn
      rw [D_diff hk, h n (by omega), ih n (by omega) (by omega)] at ht
      simpa [delay, ih (n-(k-1)) (by omega) (by omega)] using ht

end Bonacci
