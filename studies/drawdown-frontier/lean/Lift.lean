import Mix
import Mathlib.Tactic.LinearCombination

/-! Lift a continuation across a record step by balancing surplus above the floor. -/

noncomputable section
namespace RecordLaw

variable {h : ℝ → ℝ} {B m x : ℝ} {t : ℕ} {L : Law}

/-- A continuation below its current maximum is affine in initial wealth. -/
theorem affine_start (h : ℝ → ℝ) (m y : ℝ) (p : List ℝ) (F : Payoff) :
    (m - h m) * (ladder h m y p F - freeze p.length m F) =
    (y - h m) * (ladder h m m p F - freeze p.length m F) := by
  cases p with
  | nil => simp [ladder]
  | cons z p =>
    simp only [ladder, win, div_eq_mul_inv, List.length_cons]
    ring

def Balance (h : ℝ → ℝ) (m x y : ℝ) (t : ℕ) (K A : Law) : Prop :=
  ∀ F, (x - h m) * (push (max m y) K F - freeze (t+1) m F) =
    (y - h m) * (A F - freeze (t+1) m F)

theorem lift_plan (f : Floor h B) (s : State h B m x) {y : ℝ} (p : List ℝ) :
    Balance h m x y p.length (ladder h (max m y) y p)
      (ladder h m x (max m y :: p)) := by
  intro F
  have hm := f m s.1 s.2.1
  rcases le_total y m with hy|hy
  · rw [max_eq_left hy, ladder]
    have d := sub_pos.mpr hm
    have a := affine_start h m y p (fun u => F (m :: u))
    simp only [push, win, freeze, List.replicate_succ] at a ⊢
    field_simp
    linear_combination (x - h m) * a
  · have d := sub_pos.mpr (hm.trans_le hy)
    rw [max_eq_right hy, ladder]
    unfold win
    field_simp
    ring

theorem lift_child (f : Floor h B) (s : State h B m x) {y : ℝ}
    (hy : max m y ≤ B) (a : L ∈ convexHull ℝ (family h B t (max m y) y)) :
    ∃ A ∈ convexHull ℝ (family h B (t+1) m x), Balance h m x y t L A := by
  let S := convexHull ℝ (family h B (t+1) m x)
  let T := {K | ∃ A ∈ S, Balance h m x y t K A}
  have c : Convex ℝ T := by
    rintro P ⟨A, ha, ea⟩ Q ⟨D, hd, ed⟩ a b ha0 hb0 hab
    refine ⟨a • A + b • D, convex_convexHull ℝ _ ha hd ha0 hb0 hab, ?_⟩
    intro F
    have u := ea F
    have v := ed F
    simp only [push, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at u v ⊢
    linear_combination a * u + b * v + (x - y) * freeze (t+1) m F * hab
  refine convexHull_min ?_ c a
  rintro _ ⟨p, rfl, vp, rfl⟩
  refine ⟨_, subset_convexHull ℝ _ ?_, lift_plan f s p⟩
  exact ⟨max m y :: p, rfl, ⟨le_max_left _ _, hy, vp⟩, rfl⟩

end RecordLaw
