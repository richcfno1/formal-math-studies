import Initial
namespace Sun
noncomputable section

def Z (x : ℝ) := 4*x+2
def Y (x : ℝ) := 1 / Z x
def F (x : ℝ) (n : ℕ) := R x (n+1) / (Z x * R x n)
def U (x : ℝ) (n : ℕ) := Z x * R x n / R x (n+1)
def V (x : ℝ) (n : ℕ) := U x n * U x (n+1)
def D (u : ℕ → ℝ) (n : ℕ) := ((n:ℝ)+1)*(n+2)*(u n-u (n+1))
def E (u : ℕ → ℝ) (n : ℕ) := ((n:ℝ)+1)*(n+2)*(n+3)*(u n-2*u (n+1)+u (n+2))

theorem zpos {x : ℝ} (hx : 1 ≤ x) : 0 < Z x := by unfold Z; linarith
theorem upos {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 1 ≤ n) : 0 < U x n :=
  div_pos (mul_pos (zpos hx) (R_pos hx n hn)) (R_pos hx _ (by omega))
theorem inverse {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 1 ≤ n) : F x n * U x n = 1 :=
  (div_mul_div_cancel₀ (mul_pos (zpos hx) (R_pos hx n hn)).ne').trans
    (div_self (R_pos hx _ (by omega)).ne')

def A (y : ℝ) := 3/2-y
def B (y : ℝ) := y/2+3*y^2
def b (y : ℝ) := y+y^2
def J (y t : ℝ) := b y - B y / t
def L (y t : ℝ) := y^3 * (1 - 2/t)
def H (y u v : ℝ) := A y - B y * u + 2*y^3 * v

theorem normalized {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    F x (n+2) = 1 + Y x - A (Y x) / (n+3:ℝ) -
      J (Y x) (n+3) * U x (n+1) + L (Y x) (n+3) * V x n := by
  have h1 := (R_pos hx (n+1) (by omega)).ne'
  have h2 := (R_pos hx (n+2) (by omega)).ne'
  have hz := (zpos hx).ne'
  unfold F J L b B A V U Y
  field_simp
  unfold Z
  linear_combination 2 * recurrence x n

theorem inverse_D {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 1 ≤ n) :
    D (U x) n = U x n * U x (n+1) * (-D (F x) n) := by
  unfold D
  linear_combination ((n:ℝ)+1)*(n+2)*U x (n+1) * inverse hx n hn -
    ((n:ℝ)+1)*(n+2)*U x n * inverse hx (n+1) (by omega)

theorem inverse_E {x : ℝ} (hx : 1 ≤ x) (n : ℕ) (hn : 1 ≤ n) :
    E (U x) n = U x n * U x (n+1) * (-E (F x) n) +
      U x (n+1) * (-D (F x) (n+1)) * (((n:ℝ)+1)*(U x n-U x (n+2))) := by
  unfold E D
  push_cast
  linear_combination
    ((n:ℝ)+1)*(n+2)*(n+3)*U x (n+1) * inverse hx n hn -
    ((n:ℝ)+1)*(n+2)*(n+3)*(U x n + U x (n+2)) * inverse hx (n+1) (by omega) +
    ((n:ℝ)+1)*(n+2)*(n+3)*U x (n+1) * inverse hx (n+2) (by omega)

theorem product_D (x : ℝ) (n : ℕ) :
    D (V x) n = U x (n+1)*(D (U x) n + ((n:ℝ)+1)/(n+3)*D (U x) (n+1)) := by
  unfold D V
  push_cast
  field_simp
  ring

theorem product_E (x : ℝ) (n : ℕ) :
    E (V x) n = U x (n+1)*E (U x) n + U x (n+2)*
      (((n:ℝ)+1)/(n+4)*E (U x) (n+1)) + 2*((n:ℝ)+1)/((n+2)*(n+3))*D (U x) (n+1)^2 := by
  unfold E D V
  push_cast
  field_simp
  ring

end
end Sun
