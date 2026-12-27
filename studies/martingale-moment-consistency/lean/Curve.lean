import Potentials

noncomputable section
open Finset
namespace MomentPath

def room (t x : ℝ) := max (t - |x|) 0

def liftCost (t x : ℝ) := |x| * max t |x|

def cost (p : Law) (d t : ℝ) := p (liftCost t) + t * d

variable {p : Law} {d B t s : ℝ}

theorem cost_start (p : Law) (d : ℝ) : cost p d 0 = p sq := by
  have e : liftCost 0 = sq := by funext x; simp [liftCost, sq, pow_two]
  simp [cost, e]

theorem cost_finish (hp : Dist p) (d : ℝ) : cost p d 1 = p abs + d := by
  have e : p (liftCost 1) = p abs :=
    hp.eq fun x hx => by simp [liftCost, max_eq_left hx]
  simp [cost, e]

theorem cost_continuous (hp : Dist p) (d : ℝ) : Continuous (cost p d) := by
  have e : LipschitzWith 1 (fun t => p (liftCost t)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [← minus, abs_le, ← hp.const |s - t|, ← map_neg]
    have b (x : ℝ) (hx : |x| ≤ 1) :
        |liftCost s x - liftCost t x| ≤ |s-t| := by
      unfold liftCost
      rw [← mul_sub, abs_mul, abs_abs]
      refine (mul_le_of_le_one_left (abs_nonneg _) hx).trans ?_
      rcases le_total s |x| with a|a <;> rcases le_total t |x| with b|b
      · simp [max_eq_right a, max_eq_right b]
      · rw [max_eq_right a, max_eq_left b, abs_of_nonpos (by linarith : |x|-t ≤ 0)]
        linarith [neg_le_abs (s-t)]
      · rw [max_eq_left a, max_eq_right b, abs_of_nonneg (by linarith : 0 ≤ s-|x|)]
        linarith [le_abs_self (s-t)]
      rw [max_eq_left a, max_eq_left b]
    exact ⟨hp.mono fun x hx => (abs_le.mp (b x hx)).1,
      hp.mono fun x hx => (abs_le.mp (b x hx)).2⟩
  exact e.continuous.add (continuous_id.mul continuous_const)

theorem root_exists (hp : Dist p) (lo : p sq < B) (hi : B ≤ p abs + d) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ cost p d t = B := by
  obtain ⟨t,⟨h,l⟩,e⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (cost_continuous hp d).continuousOn (show B ∈ Set.Icc _ _ from
      ⟨(cost_start p d).trans_le lo.le, hi.trans_eq (cost_finish hp d).symm⟩)
  refine ⟨t,lt_of_le_of_ne h ?_,l,e⟩
  intro g
  rw [← g, cost_start] at e
  exact lo.ne e

theorem cost_secant (hp : Dist p) (h : 0 < s) (l : s ≤ t) (d : ℝ) :
    t * (cost p d s - p sq) ≤ s * (cost p d t - p sq) := by
  have e : t * (p (liftCost s) - p sq) ≤ s * (p (liftCost t) - p sq) := by
    rw [← minus, ← minus, ← scale, ← scale]
    apply hp.mono
    intro x _
    unfold liftCost sq
    rcases le_total t |x| with a|a
    · rw [max_eq_right a, max_eq_right (l.trans a)]
      exact le_of_eq (by ring)
    rw [max_eq_left a]
    rcases le_total s |x| with b|b
    · rw [max_eq_right b]
      nlinarith [mul_nonneg h.le (mul_nonneg (abs_nonneg x) (sub_nonneg.mpr a))]
    rw [max_eq_left b]
    nlinarith [mul_nonneg (sub_nonneg.mpr l) (sq_nonneg |x|)]
  unfold cost
  linarith

theorem unique_root (hp : Dist p) (lo : p sq < B) (hs : 0 < s) (ht : 0 < t)
    (a : cost p d s = B) (b : cost p d t = B) : s = t := by
  rcases lt_trichotomy s t with l|l|l
  · have e := cost_secant hp hs l.le d
    rw [a,b] at e
    exact (not_lt_of_ge e (mul_lt_mul_of_pos_right l (sub_pos.mpr lo))).elim
  · exact l
  have e := cost_secant hp ht l.le d
  rw [a,b] at e
  exact (not_lt_of_ge e (mul_lt_mul_of_pos_right l (sub_pos.mpr lo))).elim

end MomentPath
