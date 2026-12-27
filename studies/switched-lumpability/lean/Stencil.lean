import Observable

noncomputable section
namespace Lump
open Finset

/-- Evaluation of a symmetric two-by-two form at the two mixed directions. -/
def sample (a b c s t : ℝ) := ((1-s)*(1+t)*a + 2*(1+s*t)*b + (1+s)*(1-t)*c)/4

def Separates (R : ℝ → ℝ → Prop) :=
  ∀ a b c, (∀ s t, Can R s t → sample a b c s t = 0) → a = 0

def Bound (R : ℝ → ℝ → Prop) (L : ℝ) :=
  ∀ a b c e, 0 ≤ e → (∀ s t, Can R s t → |sample a b c s t| ≤ e) → |a| ≤ L*e

theorem sample_sub (a b c d e f s t : ℝ) :
    sample (a-d) (b-e) (c-f) s t = sample a b c s t - sample d e f s t := by
  unfold sample
  ring

theorem sample_sum {ι : Type} [Fintype ι] (w x y : ι → ℝ) (s t : ℝ) :
    (∑ i, w i * blend (-s) (x i) (y i) * blend t (x i) (y i)) =
    sample (∑ i, w i*x i*x i) (∑ i, w i*x i*y i) (∑ i, w i*y i*y i) s t := by
  simp only [sample, mul_sum, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro i _
  unfold blend
  ring

variable {S T : Type} [Fintype S] [Fintype T] (M : Chain S) (N : Chain T)

theorem hit_blend (s : ℝ) (i : S) :
    hit M s i = blend s (hit M 1 i) (hit M (-1) i) := by
  unfold hit
  rw [← sum_blend]
  apply sum_congr rfl
  intro j _
  unfold kernel blend
  ring

theorem res_blend (s : ℝ) (i : S) :
    residual M s i = blend s (residual M 1 i) (residual M (-1) i) := by
  have hmean (b : Bool) : mean M b (hit M s) =
      blend s (mean M b (hit M 1)) (mean M b (hit M (-1))) := by
    have e (j : S) : M.μ j * gate M b j * hit M s j =
        blend s (M.μ j * gate M b j * hit M 1 j) (M.μ j * gate M b j * hit M (-1) j) := by
      rw [hit_blend M s j]
      unfold blend
      ring
    simp only [mean, e, sum_blend]
    unfold blend
    ring
  unfold residual
  rw [hmean, hit_blend M s i]
  unfold blend
  ring

theorem evaluate (s t : ℝ) : defect M s t =
    sample (energy M) (gram M 1 (-1)) (gram M (-1) (-1)) s t := by
  rw [observable]
  unfold energy gram
  simp_rw [res_blend M (-s), res_blend M t]
  exact sample_sum _ _ _ _ _

theorem difference (s t : ℝ) : defect M s t - defect N s t =
    sample (energy M - energy N) (gram M 1 (-1) - gram N 1 (-1))
      (gram M (-1) (-1) - gram N (-1) (-1)) s t := by
  rw [evaluate, evaluate, sample_sub]

theorem recover {R : ℝ → ℝ → Prop} (hr : Separates R) (h : Indistinguishable M N R) :
    energy M = energy N := by
  apply sub_eq_zero.mp
  apply hr _ (gram M 1 (-1) - gram N 1 (-1)) (gram M (-1) (-1) - gram N (-1) (-1))
  intro s t hs
  rw [← difference, detect M h hs, sub_self]

theorem stable {R : ℝ → ℝ → Prop} {L e : ℝ} (hr : Bound R L) (he : 0 ≤ e)
    (h : ∀ s t, Can R s t → |defect M s t - defect N s t| ≤ e) :
    |energy M - energy N| ≤ L*e := by
  apply hr _ (gram M 1 (-1) - gram N 1 (-1)) (gram M (-1) (-1) - gram N (-1) (-1)) e he
  intro s t hs
  rw [← difference]
  exact h _ _ hs

end Lump
