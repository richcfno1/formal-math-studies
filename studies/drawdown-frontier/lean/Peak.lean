import Sensitivity

/-! The expected final record and the probability of completing a plan share a product. -/

noncomputable section
namespace RecordLaw

variable {B m x a r z : ℝ} {t : ℕ} {L : Law}

def floorRate (a : ℝ) : ℝ → ℝ := fun m => a * m

theorem rate_floor (ha : a < 1) (B : ℝ) : Floor (floorRate a) B :=
  fun _ hm _ => mul_lt_of_lt_one_left hm ha

def peak : ℝ → Payoff
  | m, [] => m
  | _, z :: p => peak z p

theorem peak_flat (m : ℝ) (n : ℕ) : peak m (List.replicate n m) = m := by
  induction n with
  | zero => rfl
  | succ n i => rw [List.replicate_succ, peak, i]

theorem peak_range (hm : m ≤ B) {p} (v : Plan B m p) : m ≤ peak m p ∧ peak m p ≤ B := by
  induction p generalizing m with
  | nil => exact ⟨le_rfl, hm⟩
  | cons z p ih =>
    obtain ⟨lo, hi, vp⟩ := v
    obtain ⟨l, u⟩ := ih hi vp
    exact ⟨lo.trans l, u⟩

def factor (a m z : ℝ) := (1 - a) * z / (z - a * m)

def cost (a : ℝ) : ℝ → List ℝ → ℝ
  | _, [] => 1
  | m, z :: p => factor a m z * cost a z p

theorem factor_pos (ha : a < 1) (hm : 0 < m) (lo : m ≤ z) :
    0 < factor a m z :=
  div_pos (mul_pos (sub_pos.mpr ha) (hm.trans_le lo))
    (sub_pos.mpr ((mul_lt_of_lt_one_left hm ha).trans_le lo))

theorem cost_pos (ha : a < 1) (hm : 0 < m) {p} (v : Plan B m p) :
    0 < cost a m p := by
  induction p generalizing m with
  | nil => exact zero_lt_one
  | cons z p ih =>
    obtain ⟨lo, _, vp⟩ := v
    exact mul_pos (factor_pos ha hm lo) (ih (hm.trans_le lo) vp)

theorem peak_product (ha : a < 1) (hm : 0 < m) (x : ℝ) {p} (v : Plan B m p) :
    x - a * ladder (floorRate a) m x p (peak m) = (x - a*m) * cost a m p := by
  induction p generalizing m x with
  | nil => simp [ladder, freeze, cost, peak]
  | cons z p ih =>
    obtain ⟨lo, _, vp⟩ := v
    have e := ih (hm.trans_le lo) z vp
    have d := sub_pos.mpr ((mul_lt_of_lt_one_left hm ha).trans_le lo)
    simp only [ladder, push, freeze, peak_flat, peak, cost, factor, win, floorRate] at e ⊢
    field_simp
    linear_combination (x - a*m) * e

theorem completion_product (ha : a < 1) (hm : 0 < m) (x : ℝ) {p} (v : Plan B m p)
    (ne : p ≠ []) :
    survive (floorRate a) m x p * ((1-a) * peak m p) = (x - a*m) * cost a m p := by
  suffices aux : ∀ u, Plan B m u →
      survive (floorRate a) m m u * ((1-a)*peak m u) = (m-a*m) * cost a m u by
    cases p with
    | nil => exact (ne rfl).elim
    | cons z p =>
      have e := aux _ v
      simp only [survive, win, floorRate, div_eq_mul_inv] at e ⊢
      have d := sub_pos.mpr (mul_lt_of_lt_one_left hm ha)
      apply mul_left_cancel₀ d.ne'
      linear_combination (x - a*m) * e
  intro u w
  clear v ne
  induction u generalizing m with
  | nil => simp [survive, peak, cost]; ring
  | cons z p ih =>
    obtain ⟨lo, _, vp⟩ := w
    have e := ih (hm.trans_le lo) vp
    rw [survive, peak, mul_assoc, e, cost]
    unfold win factor floorRate
    ring

end RecordLaw
