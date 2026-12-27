import Base

noncomputable section
open Finset
namespace MomentPath

def sq (x : ℝ) : ℝ := |x| ^ 2

def hinge (t x : ℝ) : ℝ := (max (|x| - t) 0)^2

def Dominates (p q : Law) : Prop := ∀ t, 0 ≤ t → p (hinge t) ≤ q (hinge t)

variable {p q r : Law} {x t : ℝ}

theorem Dom_trans (a : Dominates p q) (b : Dominates q r) : Dominates p r :=
  fun s hs => (a s hs).trans (b s hs)

theorem hinge_zero : hinge 0 = sq := by
  funext y
  simp [hinge, sq]

theorem Dominates.second (h : Dominates p q) : p sq ≤ q sq := by
  simpa [hinge_zero] using h 0 le_rfl

theorem second_le (hp : Dist p) : p sq ≤ p abs := by
  apply hp.mono
  intro y hy
  unfold sq
  nlinarith [abs_nonneg y]

theorem first_le (hp : Dist p) : p abs ≤ 1 := by
  rw [← hp.mass]
  exact hp.mono fun _ h => h

theorem first_jensen (hp : Dist p) : |p id| ≤ p abs := by
  refine abs_le.mpr ⟨?_,hp.mono fun y _ => le_abs_self y⟩
  rw [← map_neg]
  exact hp.mono fun y _ => neg_le.mp (neg_le_abs y)

theorem hinge_jensen (hp : Dist p) (t : ℝ) : hinge t (p id) ≤ p (hinge t) := by
  let a := max (|p id| - t) 0
  by_cases h : |p id| ≤ t
  · rw [hinge, max_eq_right (sub_nonpos.mpr h), zero_pow (by decide : 2 ≠ 0)]
    exact hp.pos _ (fun y _ => sq_nonneg _)
  have u : 0 ≤ a := le_max_right _ _
  have e : a = |p id| - t := max_eq_left (by linarith)
  have d : p (fun y => 2*a * |y| - (2*a*t+a^2)) ≤ p (hinge t) := by
    apply hp.mono
    intro y _
    unfold hinge
    nlinarith [sq_nonneg (max (|y| - t) 0 - a),
      mul_le_mul_of_nonneg_left (le_max_left (|y| - t) 0) u]
  rw [minus p (fun y => 2*a * |y|) (fun _ => 2*a*t+a^2), scale p _ abs, hp.const] at d
  change a^2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_left (first_jensen hp) u]

theorem Link.first (hp : Dist p) (h : Link p q) : p abs ≤ q abs := by
  obtain ⟨K,hK,rfl⟩ := h
  rw [run_eval]
  apply hp.mono
  intro y hy
  simpa [(hK y hy).2] using first_jensen (hK y hy).1

theorem Link.dominates (hp : Dist p) (h : Link p q) : Dominates p q := by
  obtain ⟨K,hK,rfl⟩ := h
  intro s _
  rw [run_eval]
  apply hp.mono
  intro y hy
  simpa [(hK y hy).2] using hinge_jensen (hK y hy).1 s

theorem supporting (hp : Dist p) (t : ℝ) :
    p sq - 2*t * p abs ≤ p (hinge t) := by
  rw [← scale, ← minus]
  apply hp.mono
  intro y _
  unfold sq hinge
  rcases le_total t |y| with d|d
  · rw [max_eq_left (sub_nonneg.mpr d)]
    nlinarith [sq_nonneg t]
  rw [max_eq_right (sub_nonpos.mpr d)]
  nlinarith [abs_nonneg y]

theorem tangent (hp : Dist p) (t : ℝ) :
    p (hinge t) + 2*t * p abs - t^2 ≤ p sq := by
  rw [← hp.const (t^2), ← scale, ← plus, ← minus]
  apply hp.mono
  intro y _
  unfold sq hinge
  rcases le_total t |y| with d|d
  · rw [max_eq_left (sub_nonneg.mpr d)]
    exact le_of_eq (by ring)
  rw [max_eq_right (sub_nonpos.mpr d)]
  nlinarith [sq_nonneg (|y| - t)]

theorem squared_gap (hp : Dist p) (hq : Dist q) (h : Dominates p q) (l : p abs ≤ q abs) :
    (q abs - p abs)^2 ≤ q sq - p sq := by
  have e := (supporting hp _).trans (h _ (sub_nonneg.mpr l))
  linarith [tangent hq (q abs - p abs)]

end MomentPath
