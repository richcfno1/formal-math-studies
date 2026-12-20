import Basis
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace FibTrees
noncomputable section
open scoped goldenRatio
open Real
variable {p q x y z : Point} {d : Bool}

def val (p : Point) : ℝ := p.1+p.2*φ
def cap : ℝ := 1+2*φ
def O : Point := (0,0)
def E : Point := (1,2)
def pivot : Point := (0,1)
def Inside (p : Point) := 0 < val p ∧ val p < cap

theorem small : 3/2 < φ := by
  nlinarith [one_lt_goldenRatio,goldenRatio_sq]

theorem cap_eq : cap=φ^3 := by
  unfold cap
  linear_combination -(φ+1)*goldenRatio_sq

@[simp] theorem val_o : val O=0 := by simp [O,val]
@[simp] theorem val_e : val E=cap := by simp [E,val,cap]
@[simp] theorem val_pivot : val pivot=φ := by simp [pivot,val]

theorem middle : Inside pivot := by
  rw [Inside,val_pivot,cap]
  constructor <;> linarith [small]

theorem val_L (p : Point) : val (L p)=φ*(val p-φ) := by
  simp only [val,L,Int.cast_sub,Int.cast_one,Int.cast_add]
  linear_combination (1-p.2)*goldenRatio_sq

theorem val_R (p : Point) : val (R p)=(φ+1)*val p := by
  simp only [val,R,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  linear_combination -p.2*goldenRatio_sq

theorem right_gap (p : Point) : val (R p) - cap=(φ+1)*(val p-φ) := by
  rw [val_R,cap]
  linear_combination goldenRatio_sq

theorem left_gap (p : Point) : val (L p) - cap=φ*(val p-cap) := by
  rw [val_L,cap]
  linear_combination goldenRatio_sq

theorem images (h : Inside p) :
    Inside (up d p) ∧ (d=false → φ < val (up d p)) ∧ (d=true → val (up d p)<φ) := by
  obtain ⟨a,b⟩ := h
  have hp := one_lt_goldenRatio
  cases d
  · have e := down_up false p
    change L (up false p) = p at e
    rw [←e,val_L] at a
    have c : φ < val (up false p) := by nlinarith
    have g := left_gap (up false p)
    rw [e] at g
    exact ⟨⟨by linarith,by nlinarith⟩,fun _ => c,by simp⟩
  · have e := down_up true p
    change R (up true p) = p at e
    have g := right_gap (up true p)
    rw [e] at g
    have c : val (up true p)<φ := by nlinarith
    rw [←e,val_R] at a
    exact ⟨⟨by nlinarith,lt_trans c (by unfold cap;linarith)⟩,by simp,fun _ => c⟩

theorem up_inside (d : Bool) (h : Inside p) : Inside (up d p) := (images (d:=d) h).1
theorem preserved (a : Inside x) (h : Path x y) : Inside y := by
  induction h with
  | root => exact a
  | more d _ h => exact up_inside d (h a)

theorem directions (a : Inside (down d p)) :
    (d=false → φ < val p) ∧ (d=true → val p<φ) := by
  simpa only [up_down] using (images (d:=d) a).2

theorem inside_L (h : Inside p) (a : φ < val p) : Inside (L p) := by
  refine ⟨by rw [val_L];exact mul_pos goldenRatio_pos (sub_pos.mpr a),?_⟩
  have b := mul_neg_of_pos_of_neg goldenRatio_pos (sub_neg.mpr h.2)
  rwa [←left_gap,sub_neg] at b

theorem inside_R (h : Inside p) (a : val p < φ) : Inside (R p) := by
  have hp : 0 < φ+1 := by linarith [small]
  refine ⟨by rw [val_R];exact mul_pos hp h.1,?_⟩
  have b := mul_neg_of_pos_of_neg hp (sub_neg.mpr a)
  rwa [←right_gap,sub_neg] at b

theorem eq_pivot (h : val p = φ) : p=pivot := by
  obtain ⟨a,b⟩ := p
  change (a:ℝ)+b*φ=φ at h
  by_cases hb : b=1
  · subst b
    simp at h
    simp [pivot,h]
  have ne : (b:ℝ)-1 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hb
  have e : φ= (-a:ℝ)/(b-1) := (eq_div_iff ne).mpr (by linarith)
  have eq : φ= ((-(a:ℚ)/(b-1):ℚ):ℝ) := by push_cast; exact e
  exact (goldenRatio_irrational.ne_rat _ eq).elim

end
end FibTrees
