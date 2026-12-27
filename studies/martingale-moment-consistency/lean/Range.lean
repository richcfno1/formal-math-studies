import Support

noncomputable section
open Finset
namespace MomentPath

def raised (t x : ℝ) := max t |x|
def floorMoment (p : Law) (t : ℝ) := p (fun x => raised t x ^ 2)

variable {p : Law} {b B t : ℝ}

theorem water_level (hp : Dist p) (hl : p abs ≤ b) (hu : b ≤ 1) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ p (raised t) = b := by
  have f : LipschitzWith 1 (fun t => p (raised t)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [← minus, abs_le, ← hp.const |x-y|, ← map_neg]
    have e (z : ℝ) : raised x z - raised y z ≤ |x-y| := by
      unfold raised
      rw [sub_le_iff_le_add, max_le_iff]
      constructor
      · linarith [le_abs_self (x-y), le_max_left y |z|]
      linarith [abs_nonneg (x-y), le_max_right y |z|]
    have d (z : ℝ) : -|x-y| ≤ raised x z - raised y z := by
      unfold raised
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', max_le_iff]
      constructor
      · linarith [neg_le_abs (x-y), le_max_left x |z|]
      linarith [abs_nonneg (x-y), le_max_right x |z|]
    exact ⟨hp.mono fun z _ => d z, hp.mono fun z _ => e z⟩
  have g : p (raised 0) = p abs := by
    apply hp.eq
    intro x _
    simp [raised]
  have h : p (raised 1) = 1 :=
    (hp.eq (g := fun _ => 1) (fun x hx => max_eq_left hx)).trans hp.mass
  obtain ⟨s,⟨a,c⟩,r⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    f.continuous.continuousOn (show b ∈ Set.Icc _ _ from ⟨g.trans_le hl,hu.trans_eq h.symm⟩)
  exact ⟨s,a,c,r⟩

theorem raised_identity (hp : Dist p) (t : ℝ) :
    floorMoment p t = p (hinge t) + 2*t * p (raised t) - t^2 := by
  rw [floorMoment, ← hp.const (t^2), ← scale, ← plus, ← minus]
  apply hp.eq
  intro x _
  unfold raised hinge
  rcases le_total t |x| with h|h
  · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h)]
  ring

theorem raised_bound (hp : Dist p) (s t : ℝ) :
    p (hinge s) + 2*s * p (raised t) - s^2 ≤ floorMoment p t := by
  rw [floorMoment, ← hp.const (s^2), ← scale, ← plus, ← minus]
  apply hp.mono
  intro x _
  unfold hinge raised
  rcases le_total |x| s with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    nlinarith [sq_nonneg (max t |x|-s)]
  rw [max_eq_left (sub_nonneg.mpr h)]
  nlinarith [sq_le_sq₀ (sub_nonneg.mpr h)
    (sub_nonneg.mpr (h.trans (le_max_right t _))) |>.mpr (by linarith [le_max_right t |x|])]

theorem sharp_interval (hp : Dist p) (ht : 0 ≤ t) (e : p (raised t) = b) :
    Pass p b B ↔ floorMoment p t ≤ B ∧ B ≤ b := by
  rw [pass_iff_gate hp]
  constructor
  · intro g
    rw [raised_identity hp, e]
    exact ⟨g.2.2 _ ht,g.2.1⟩
  rintro ⟨l,u⟩
  subst b
  exact ⟨hp.mono (fun _ _ => le_max_right _ _),u,fun s _ => (raised_bound hp s t).trans l⟩

end MomentPath
