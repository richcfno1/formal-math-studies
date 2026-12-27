import Synthesis

open Finset
open scoped Classical
noncomputable section
namespace Echo
variable {a b m v w R p q : ℕ → ℝ} {n i j k : ℕ} {ε : ℝ}

theorem inside (h : Caps R n) (g : Box R a n) : ∀ i < n, |a i| < 1 :=
  fun i hi => (g i hi).trans_lt (h i hi).2

theorem cap_box (h : Caps R n) : Box R R n :=
  fun i hi => (abs_of_pos (h i hi).1).le

theorem cap_pos (h : Caps R n) : 0 < D R n := dpos (inside h (cap_box h))

theorem D_bound (h : Caps R n) (g : Box R a n) : D R n ≤ D a n := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    have hR : Caps R n := fun i hi => h i (by omega)
    have ha : Box R a n := fun i hi => g i (by omega)
    obtain ⟨hp,hu⟩ := h n (by omega)
    have hb := g n (by omega)
    rw [D,D]
    refine mul_le_mul (ih hR ha) ?_ (by nlinarith) (dpos (inside hR ha)).le
    nlinarith [sq_abs (a n),pow_le_pow_left₀ (abs_nonneg _) hb 2]

theorem coeff_nonneg (h : ∀ j < n, 0 ≤ a j) (i : ℕ) :
    0 ≤ P a n i ∧ 0 ≤ Q a n i := by
  induction n generalizing i with
  | zero => simp [P,Q,pair,seed]; split <;> norm_num
  | succ n ih =>
    have he := ih (fun j hj => h j (by omega))
    have hp : 0 ≤ up (P a n) i := by
      cases i with
      | zero => exact le_rfl
      | succ i => exact (he i).1
    rw [stepP,stepQ]
    exact ⟨add_nonneg hp (mul_nonneg (h n (by omega)) (he i).2),
      add_nonneg (he i).2 (mul_nonneg (h n (by omega)) hp)⟩

theorem triangle {x y c X Y C : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hc : |c| ≤ C) :
    |x + c * y| ≤ X + C * Y := by
  refine (abs_add_le _ _).trans (add_le_add hx ?_)
  rw [abs_mul]
  exact mul_le_mul hc hy (abs_nonneg _) ((abs_nonneg _).trans hc)

theorem coeff_bound (g : Box R a n) (i : ℕ) :
    |P a n i| ≤ P R n i ∧ |Q a n i| ≤ Q R n i := by
  induction n generalizing i with
  | zero => simp [P,Q,pair,seed]; split <;> norm_num
  | succ n ih =>
    have he := ih (fun j hj => g j (by omega))
    have hp : |up (P a n) i| ≤ up (P R n) i := by
      cases i with
      | zero => simp [up]
      | succ i => exact (he i).1
    rw [stepP,stepP,stepQ,stepQ]
    exact ⟨triangle hp (he i).2 (g n (by omega)), triangle (he i).2 hp (g n (by omega))⟩

theorem form_nonneg (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (n k : ℕ) : 0 ≤ form w p q n k :=
  sum_nonneg fun i _ => mul_nonneg (hp i) (sum_nonneg fun j _ => mul_nonneg (hq j) (hw _))

theorem majorize {u U V : ℕ → ℝ} (hu : ∀ i ≤ n+1, |u i| ≤ w i)
    (hp : ∀ i, |p i| ≤ U i) (hq : ∀ j, |q j| ≤ V j) :
    |form u p q (n+1) n| ≤ form w U V (n+1) n := by
  unfold form row
  simp only [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  have hk := hu (lag j i) (lag_bound (by have := mem_range.mp hj; omega)
    (by have := mem_range.mp hi; omega))
  rw [abs_mul,abs_mul]
  exact mul_le_mul (hp i)
    (mul_le_mul (hq j) hk (abs_nonneg _) ((abs_nonneg _).trans (hq j)))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (hp i))

end Echo
