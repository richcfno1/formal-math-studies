import Charging
import OnlyBypass

/-! The cost of redirecting a tour and a sharp bound on the sum of odds. -/
namespace Kemeny
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {P : V → V → ℝ} {f : V → V} {x : ℝ}

/-- Only evaluated at tours of strictly positive weight. -/
def odds (P : V → V → ℝ) (f : V → V) : ℝ := ∑ i, (1 - P i (f i)) / P i (f i)

def price (n : ℕ) (x : ℝ) : ℝ := (n - 1 : ℝ) * (1 - x)

def bill (P : V → V → ℝ) (f : V → V) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase (f i), wt P (change f i j) * cost (excess P) (change f i j)

theorem redirect_cost (hf : Tour f) (i j : V) (x : ℝ) :
    cost x (change f i j) = price (Fintype.card V) x +
      ((roots (change f i j)).card - 1 + x) *
        ((Fintype.card V : ℝ) - 1 - (roots (change f i j)).card) := by
  rw [cost, pairs_eq ⟨i, change_root hf i j⟩, price]
  ring

theorem redirect_min (hf : Tour f) (i j : V) (hj : j ≠ f i) (hx : 0 ≤ x) :
    price (Fintype.card V) x ≤ cost x (change f i j) := by
  obtain ⟨hl, hu⟩ := change_bounds hf i j hj
  have hlo : (1 : ℝ) ≤ (roots (change f i j)).card := by exact_mod_cast hl
  have hup : ((roots (change f i j)).card : ℝ) + 1 ≤ Fintype.card V := by exact_mod_cast hu
  rw [redirect_cost hf i j]
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) (by linarith))

theorem redirect_eq (hf : Tour f) (i j : V) (hj : j ≠ f i) (hx : 0 < x)
    (he : cost x (change f i j) = price (Fintype.card V) x) : j = f (f i) := by
  have hlo : (1 : ℝ) ≤ (roots (change f i j)).card := by
    exact_mod_cast (change_bounds hf i j hj).1
  rw [redirect_cost hf i j, add_eq_left] at he
  have hz := (mul_eq_zero.mp he).resolve_left (by linarith)
  apply change_only_bypass hf hj
  have : ((roots (change f i j)).card : ℝ) + 1 = Fintype.card V := by linarith
  exact_mod_cast this

theorem wt_change (hp : Law P) (hf : f ∈ supported P) (i j : V) :
    wt P (change f i j) = wt P f * (P i j / P i (f i)) := by
  have h := step_pos hp hf i
  rw [← mul_div_assoc, eq_div_iff h.ne']
  unfold wt
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun k => P k (f k)) (mem_univ i),
    change_self]
  have hs : ∏ k ∈ univ.erase i, P k (change f i j k) = ∏ k ∈ univ.erase i, P k (f k) :=
    prod_congr rfl fun k hk => by rw [change_ne (mem_erase.mp hk).1]
  rw [hs]
  ring

theorem baseline (hp : Law P) (hf : f ∈ supported P) (x : ℝ) :
    wt P f * (odds P f * price (Fintype.card V) x) =
      ∑ i, ∑ j ∈ univ.erase (f i), wt P (change f i j) * price (Fintype.card V) x := by
  rw [odds, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [wt_change hp hf]
  rw [← sum_mul, ← mul_sum, ← sum_div, sum_erase_eq_sub (mem_univ _), hp.2]
  ring

theorem bill_lower (hp : Law P) (hd : 0 < oneMass P) (hf : f ∈ supported P) :
    wt P f * (odds P f * price (Fintype.card V) (excess P)) ≤ bill P f := by
  rw [baseline hp hf]
  exact sum_le_sum fun i _ => sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (redirect_min (mem_supported.mp hf).1 i j
      (mem_erase.mp hj).1 (excess_nonneg hp hd)) (wt_nonneg hp _)

theorem bill_upper (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1) :
    ∑ f ∈ supported P, bill P f ≤
      ∑ f ∈ supported P, wt P f * (Fintype.card V * excess P) := by
  rw [← balance hd]
  exact redirect_sum P (fun g => wt P g * cost (excess P) g) fun g hg =>
    le_trans (mul_nonneg (sub_nonneg.mpr hx.le)
      (mul_nonneg (wt_nonneg hp g) (Nat.cast_nonneg _))) (outside_bound hp hg _)

theorem odds_stability (hp : Law P) (hd : 0 < oneMass P) (hx : excess P < 1) :
    ∃ f ∈ supported P, odds P f * price (Fintype.card V) (excess P) ≤
      Fintype.card V * excess P := by
  obtain ⟨f, hf, h⟩ := select_tour hp hd hx
  exact ⟨f, hf, le_of_mul_le_mul_left ((bill_lower hp hd hf).trans h) (mem_supported.mp hf).2⟩

end
end Kemeny
