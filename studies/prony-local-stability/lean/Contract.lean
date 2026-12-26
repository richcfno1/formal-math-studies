import Radius

/-! Interior interpolation of trimmed corner segments. -/

noncomputable section
namespace Prony
open Finset

def blend (t : ℝ) (p q : ℕ → ℝ) (k : ℕ) : ℝ := (1-t)*p k + t*q k

def scaled (e : ℝ) (d : ℕ → ℝ) (k : ℕ) : ℝ := e*d k

/-- Move any point of the box toward both opposite corners. The open
segment between the resulting points fits in a strictly smaller box,
even if some moment budgets vanish. -/
theorem contract {n : ℕ} {m d p : ℕ → ℝ} {e r t : ℝ}
    (hd : ∀ k, k < 2*n → 0 ≤ d k) (hp : Box n m (scaled e d) p)
    (he : 0 < e) (hr : r ∈ Set.Ioc (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ∃ s : ℝ, 0 ≤ s ∧ s < e ∧ Box n m (scaled s d)
      (blend t (blend r p (low m (scaled e d))) (blend r p (high m (scaled e d)))) := by
  have hr' := sub_nonneg.mpr hr.2
  have hlt : |1 - 2*t| < 1 := by
    rw [abs_lt]
    constructor <;> linarith only [ht.1, ht.2]
  refine ⟨((1-r) + r * |1-2*t|) * e,
    mul_nonneg (add_nonneg hr' (mul_nonneg hr.1.le (abs_nonneg _))) he.le, ?_, ?_⟩
  · exact mul_lt_of_lt_one_left he (by linarith only [mul_lt_mul_of_pos_left hlt hr.1])
  · intro k hk
    have heq : m k - blend t (blend r p (low m (scaled e d)))
        (blend r p (high m (scaled e d))) k =
        (1-r)*(m k - p k) - r*(1-2*t)*(-1)^k*(e*d k) := by
      unfold blend low high scaled
      ring
    rw [heq]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg hr', abs_mul, abs_mul, abs_mul, abs_of_nonneg hr.1.le,
      abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (mul_nonneg he.le (hd k hk))]
    apply (add_le_add_left (mul_le_mul_of_nonneg_left (hp k hk) hr') _).trans_eq
    unfold scaled
    ring

theorem blend_alt {n : ℕ} {p q : ℕ → ℝ} {r : ℝ} (h : Alt n p q) (hr : 0 < r) :
    Alt n (blend r q p) q ∧ Alt n p (blend r p q) := by
  constructor <;> intro k hk <;> unfold blend <;>
    linarith only [mul_le_mul_of_nonneg_left (h k hk) hr.le]

/-- A common positive step size keeps both affine perturbations within
the prescribed absolute error on all observed moments. -/
theorem small_blend (n : ℕ) (p q w : ℕ → ℝ) {e : ℝ} (he : 0 < e) :
    ∃ r ∈ Set.Ioc (0:ℝ) 1,
      Box n p (budget e 1) (blend r p q) ∧ Box n p (budget e 1) (blend r p w) := by
  let d (k : ℕ) := |p k - q k| + |p k - w k|
  let B := e + ∑ k ∈ range (2*n), d k
  have hd (k : ℕ) (_ : k ∈ range (2*n)) : 0 ≤ d k := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have heB : e ≤ B := le_add_of_nonneg_right (sum_nonneg hd)
  have hb := he.trans_le heB
  have hr : 0 < e / B := div_pos he hb
  have hstep (u : ℕ → ℝ) (hu : ∀ k, |p k - u k| ≤ d k) :
      Box n p (budget e 1) (blend (e / B) p u) := by
    intro k hk
    rw [show p k - blend (e / B) p u k = (e / B) * (p k - u k) by unfold blend; ring,
      abs_mul, abs_of_pos hr, budget, one_pow, mul_one]
    have huB : |p k - u k| ≤ B := (hu k).trans
      ((single_le_sum hd (mem_range.mpr hk)).trans (le_add_of_nonneg_left he.le))
    exact (mul_le_mul_of_nonneg_left huB hr.le).trans_eq (div_mul_cancel₀ _ hb.ne')
  exact ⟨e / B, ⟨hr, (div_le_one hb).mpr heB⟩,
    hstep q (fun _ => le_add_of_nonneg_right (abs_nonneg _)),
    hstep w (fun _ => le_add_of_nonneg_left (abs_nonneg _))⟩

end Prony
