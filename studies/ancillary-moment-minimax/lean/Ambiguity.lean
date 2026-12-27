import Calibration

/-! Ambiguity sets in signed barycentric coordinates, with a free mass at each extra horizon. -/

noncomputable section
namespace Ancillary

open Finset

variable {I J : Type} [Fintype I] [Fintype J]

def residual (p : I → ℝ) (A : J → I → ℝ) (u : J → ℝ) (i : I) : ℝ :=
  p i - mix u (fun j => A j i)

def Law (p : I → ℝ) (A : J → I → ℝ) (u : J → ℝ) : Prop :=
  (∀ i, 0 ≤ residual p A u i) ∧ ∀ j, 0 ≤ u j

def pay (p : I → ℝ) (A : J → I → ℝ) (u : J → ℝ) (X : I → ℝ) (Y : J → ℝ) : ℝ :=
  mix (residual p A u) X + mix u Y

theorem pay_eq (p : I → ℝ) (A : J → I → ℝ) (u : J → ℝ) (X : I → ℝ) (Y : J → ℝ) :
    pay p A u X Y = mix p X + mix u (fun j => Y j - mix (A j) X) := by
  unfold pay residual mix
  simp only [sub_mul, sum_sub_distrib, mul_sub, sum_mul, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun i j => u j * A j i * X i)]
  simp only [mul_assoc]
  ring

theorem pay_moment {A : J → I → ℝ} (p : I → ℝ) (u : J → ℝ) {X : I → ℝ} {Y : J → ℝ}
    (h : ∀ j, mix (A j) X = Y j) : pay p A u X Y = mix p X := by
  rw [pay_eq]
  simp only [h,sub_self]
  simp [mix]

theorem total_mass {p : I → ℝ} {A : J → I → ℝ} (u : J → ℝ)
    (h : ∑ i, p i = 1) (g : ∀ j, ∑ i, A j i = 1) :
    (∑ i, residual p A u i) + (∑ j, u j) = 1 := by
  have eq := pay_moment (A := A) p u (X := fun _ => 1) (Y := fun _ => 1)
    (fun j => by simpa [mix] using g j)
  simpa [pay,mix,h] using eq

theorem pay_zero (p : I → ℝ) (A : J → I → ℝ) (X : I → ℝ) (Y : J → ℝ) :
    pay p A 0 X Y = mix p X := by
  simp [pay_eq,mix]

omit [Fintype I] in
theorem zero_law {p : I → ℝ} (hp : ∀ i, 0 < p i) (A : J → I → ℝ) : Law p A 0 := by
  exact ⟨fun i => by simpa [residual,mix] using (hp i).le,fun _ => le_rfl⟩

omit [Fintype I] in
theorem small_move {p : I → ℝ} (hp : ∀ i, 0 < p i) (a : I → ℝ) (s : Finset I) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ s, t*a i ≤ p i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx,b⟩ := ih
    obtain ⟨y,hy,c⟩ : ∃ y : ℝ, 0 < y ∧ y*a i ≤ p i := by
      rcases le_or_gt (a i) 0 with h|h
      · exact ⟨1,by norm_num,by simpa using h.trans (hp i).le⟩
      · exact ⟨p i/a i,div_pos (hp i) h,(div_mul_cancel₀ _ h.ne').le⟩
    have t := lt_min hx hy
    refine ⟨_,t,fun j h => ?_⟩
    rcases le_or_gt (a j) 0 with z|z
    · exact (mul_nonpos_of_nonneg_of_nonpos t.le z).trans (hp j).le
    rcases mem_insert.mp h with rfl|w
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) z.le).trans c
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) z.le).trans (b j w)

theorem budget_iff {p : I → ℝ} (hp : ∀ i, 0 < p i) (A : J → I → ℝ)
    (X : I → ℝ) (Y : J → ℝ) :
    (∀ u, Law p A u → pay p A u X Y ≤ mix p X) ↔ ∀ j, Y j ≤ mix (A j) X := by
  classical
  constructor
  · intro h j
    obtain ⟨t,ht,g⟩ := small_move hp (A j) univ
    let u (k : J) : ℝ := if k = j then t else 0
    have a : Law p A u := by
      constructor
      · intro i
        rw [residual,sub_nonneg]
        simpa [mix,u,ite_mul] using g i (mem_univ i)
      · intro k
        unfold u
        split <;> linarith
    have b := h u a
    rw [pay_eq] at b
    have z : t * (Y j - mix (A j) X) ≤ 0 := by
      have w : mix u (fun k => Y k - mix (A k) X) ≤ 0 := by linarith
      simpa [mix,u,ite_mul] using w
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right z ht)
  · intro h u hu
    rw [pay_eq]
    exact add_le_of_nonpos_right (sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hu.2 j) (sub_nonpos.mpr (h j)))

end Ancillary
