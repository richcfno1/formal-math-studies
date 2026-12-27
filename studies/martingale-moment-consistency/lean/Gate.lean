import Curve

noncomputable section
open Finset
namespace MomentPath

def Gate (p : Law) (b B : ℝ) : Prop :=
  p abs ≤ b ∧ B ≤ b ∧ ∀ s, 0 ≤ s → p (hinge s) + 2*s*b - s^2 ≤ B

variable {p q : Law} {b B t : ℝ}

theorem gate_of_comparison (hq : Dist q) (h : Dominates p q) (a : p abs ≤ q abs) :
    Gate p (q abs) (q sq) :=
  ⟨a, second_le hq, fun s hs => by linarith [tangent hq s, h s hs]⟩

theorem Gate.lower (hp : Dist p) (g : Gate p b B) : p sq + (b - p abs)^2 ≤ B := by
  linarith [g.2.2 _ (sub_nonneg.mpr g.1), supporting hp (b - p abs)]

theorem budget_identity (hp : Dist p) (t b : ℝ) :
    p (hinge t) + 2*t*b - t^2 =
    cost p (b - p abs) t + t * (b - p abs - p (room t)) := by
  have e : p (hinge t) + 2*t * p abs - t^2 = p (liftCost t) - t * p (room t) := by
    rw [← hp.const (t^2), ← scale, ← scale, ← minus, ← plus, ← minus]
    apply hp.eq
    intro x _
    unfold hinge liftCost room
    rcases le_total t |x| with a|a
    · rw [max_eq_left (sub_nonneg.mpr a), max_eq_right a, max_eq_right (sub_nonpos.mpr a)]
      ring
    rw [max_eq_right (sub_nonpos.mpr a), max_eq_left a, max_eq_left (sub_nonneg.mpr a)]
    ring
  unfold cost
  linarith

theorem capacity (hp : Dist p) (g : Gate p b B) (ht : 0 < t)
    (e : cost p (b - p abs) t = B) : b - p abs ≤ p (room t) := by
  have h := g.2.2 t ht.le
  rw [budget_identity hp, e] at h
  nlinarith

end MomentPath
