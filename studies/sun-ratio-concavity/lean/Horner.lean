import Recurrence

/- Horner lists. The evaluator is over the reals, the certificates over ℕ. -/
namespace Sun.Poly
noncomputable section
abbrev P := List ℕ
def val (x : ℝ) : P → ℝ
| [] => 0
| a::p => a + x * val x p
def add : P → P → P
| [], q => q
| a::p, [] => a::p
| a::p, b::q => (a+b) :: add p q
def scale (c : ℕ) : P → P
| [] => []
| a::p => (c*a) :: scale c p
def mul : P → P → P
| [], _ => []
| a::p, q => add (scale a q) (0 :: mul p q)
def le : P → P → Bool
| [], _ => true
| a::p, [] => (a == 0) && le p []
| a::p, b::q => decide (a ≤ b) && le p q
def lt (p q : P) : Bool := decide (p.headD 0 < q.headD 0) && le p q

theorem val_add (x : ℝ) (p q : P) : val x (add p q) = val x p + val x q := by
  induction p generalizing q with
  | nil => simp [add,val]
  | cons a p ih =>
    cases q with
    | nil => simp [add,val]
    | cons b q => simp only [add,val, Nat.cast_add,ih]; ring

theorem val_scale (x : ℝ) (a : ℕ) (p : P) : val x (scale a p) = a * val x p := by
  induction p with
  | nil => simp [scale,val]
  | cons b p ih => simp only [scale,val,Nat.cast_mul,ih]; ring

theorem val_mul (x : ℝ) (p q : P) : val x (mul p q) = val x p * val x q := by
  induction p with
  | nil => simp [mul,val]
  | cons a p ih => simp only [mul,val,val_add,val_scale,Nat.cast_zero,ih]; ring

theorem val_nn {x : ℝ} (hx : 0 ≤ x) (p : P) : 0 ≤ val x p := by
  induction p with
  | nil => simp [val]
  | cons a p ih => rw [val]; positivity

theorem val_le {x : ℝ} (hx : 0 ≤ x) {p q : P} (h : le p q = true) :
    val x p ≤ val x q := by
  induction p generalizing q with
  | nil => exact val_nn hx q
  | cons a p ih =>
    cases q with
    | nil =>
      simp [le] at h
      simp only [h.1,val,Nat.cast_zero,zero_add]
      simpa [val] using mul_le_mul_of_nonneg_left (ih h.2) hx
    | cons b q =>
      simp [le] at h
      rw [val,val]
      exact add_le_add (by exact_mod_cast h.1) (mul_le_mul_of_nonneg_left (ih h.2) hx)

theorem val_lt {x : ℝ} (hx : 0 ≤ x) {p q : P} (h : lt p q = true) :
    val x p < val x q := by
  cases q with
  | nil => simp [lt] at h
  | cons b q =>
    cases p with
    | nil =>
      have e : (0:ℝ) < b := by exact_mod_cast (show 0 < b by simpa [lt,le] using h)
      rw [val,val]
      exact add_pos_of_pos_of_nonneg e (mul_nonneg hx (val_nn hx q))
    | cons a p =>
      simp [lt,le] at h
      rw [val,val]
      exact add_lt_add_of_lt_of_le (by exact_mod_cast h.1)
        (mul_le_mul_of_nonneg_left (val_le hx h.2.2) hx)
end
end Sun.Poly
