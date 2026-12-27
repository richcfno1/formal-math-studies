import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Expectations for a binomial observation, with the parameter scaled to [-1,1]. -/

noncomputable section
namespace Ancillary

def mean : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ
  | 0, _, k, f => f k
  | n+1, x, k, f => (1-x)/2 * mean n x k f + (1+x)/2 * mean n x (k+1) f

def risk (n : ℕ) (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  mean n x 0 (fun k => (f k - x)^2)

theorem mean_const (n : ℕ) (x : ℝ) (k : ℕ) (a : ℝ) :
    mean n x k (fun _ => a) = a := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [mean, ih, ih]; ring

theorem mean_add (n : ℕ) (x : ℝ) (k : ℕ) (f g : ℕ → ℝ) :
    mean n x k (fun y => f y + g y) = mean n x k f + mean n x k g := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [mean, ih]; ring

theorem mean_scale (n : ℕ) (x : ℝ) (k : ℕ) (z : ℝ) (f : ℕ → ℝ) :
    mean n x k (fun y => z * f y) = z * mean n x k f := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [mean, ih]; ring

theorem mean_congr {n k : ℕ} {f g : ℕ → ℝ} (x : ℝ)
    (h : ∀ j, k ≤ j → j ≤ k+n → f j = g j) : mean n x k f = mean n x k g := by
  induction n generalizing k with
  | zero => exact h k le_rfl le_rfl
  | succ n ih =>
    simp only [mean]
    rw [ih (k := k) (fun _ a b => h _ a (by omega)),
      ih (k := k+1) (fun _ a b => h _ (by omega) (by omega))]

theorem mean_nonneg {n k : ℕ} {f : ℕ → ℝ} {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1)
    (h : ∀ j, 0 ≤ f j) : 0 ≤ mean n x k f := by
  induction n generalizing k with
  | zero => exact h k
  | succ n ih =>
    rw [mean]
    exact add_nonneg (mul_nonneg (by linarith) ih) (mul_nonneg (by linarith) ih)

theorem mean_pos {n k m : ℕ} {f : ℕ → ℝ} {x : ℝ} (hl : -1 < x) (hu : x < 1)
    (h : ∀ j, 0 ≤ f j) (lb : k ≤ m) (ub : m ≤ k+n) (p : 0 < f m) :
    0 < mean n x k f := by
  induction n generalizing k with
  | zero =>
    have : m = k := by omega
    subst m
    exact p
  | succ n ih =>
    rw [mean]
    rcases lb.eq_or_lt with a|a
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (ih lb (by omega)))
        (mul_nonneg (by linarith) (mean_nonneg hl.le hu.le h))
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith) (mean_nonneg hl.le hu.le h))
        (mul_pos (by linarith) (ih (k := k+1) (by omega) (by omega)))

theorem risk_congr {n : ℕ} {f g : ℕ → ℝ} (x : ℝ) (h : ∀ k ≤ n, f k = g k) :
    risk n f x = risk n g x := by
  apply mean_congr
  intro j _ b
  rw [h j (by omega)]

theorem risk_nonneg (n : ℕ) (f : ℕ → ℝ) {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) :
    0 ≤ risk n f x := mean_nonneg hl hu (fun _ => sq_nonneg _)

/-- Estimator proportional to the signed sum, with a free slope. -/
def line (n : ℕ) (u : ℝ) (j : ℕ) : ℝ := u * (2*j - n : ℝ)

def cap (P Q x : ℝ) : ℝ := P*(1-x^2) + Q*x^2

theorem quadratic (n : ℕ) (x : ℝ) (k : ℕ) (u b : ℝ) :
    mean n x k (fun j => (u * (2*(j : ℝ)) + b)^2) =
    n*u^2*(1-x^2) + (u * (2*k + n*(1+x)) + b)^2 := by
  induction n generalizing k with
  | zero => simp [mean]
  | succ n ih =>
    rw [mean, ih, ih]
    push_cast
    ring

theorem risk_line (n : ℕ) (u x : ℝ) :
    risk n (line n u) x = cap (n*u^2) ((1-n*u)^2) x := by
  unfold risk
  rw [show (fun j => (line n u j - x)^2) = (fun j : ℕ => (u*(2*(j : ℝ)) + (-u*n-x))^2)
    from funext fun j => by unfold line; ring, quadratic, cap]
  push_cast
  ring

def shrink (n : ℕ) (a : ℝ) : ℕ → ℝ := line n (1/(n+a))

def centre (n : ℕ) (a : ℝ) : ℝ := n/(n+a)^2

def edge (n : ℕ) (a : ℝ) : ℝ := a^2/(n+a)^2

theorem shrink_risk (n : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    risk n (shrink n a) x = cap (centre n a) (edge n a) x := by
  have p : 0 < (n : ℝ) + a := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ha
  rw [shrink, risk_line, centre, edge]
  congr 1 <;> field_simp
  ring

theorem shrink_support (n : ℕ) {a : ℝ} (ha : 0 < a) :
    a*centre n a + edge n a = a/(n+a) := by
  have p : 0 < (n : ℝ) + a := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ha
  unfold centre edge
  field_simp

end Ancillary
