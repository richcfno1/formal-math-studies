import Definition

namespace Gao

open SimpleGraph
open scoped Classical
noncomputable section

variable {a b x y : ℝ}

theorem fracRange (a : ℝ) (h : 0 ≤ a) :
    0 ≤ frac a ∧ frac a ≤ a ∧ frac a ≤ 1 := by
  unfold frac
  have p : 0 < 1+a := by linarith
  refine ⟨by positivity,(div_le_iff₀ p).mpr ?_,(div_le_iff₀ p).mpr ?_⟩
  · nlinarith
  · linarith

theorem fracMono (p : 0 ≤ a) (q : a ≤ b) : frac a ≤ frac b := by
  unfold frac
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem fracInc (p : 1 ≤ a) (q : a ≤ b) :
    4*(frac b - frac a) ≤ b - a := by
  have z : 0 ≤ b := by linarith
  unfold frac
  field_simp
  have l : 4 ≤ (1+a)*(1+b) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right l (sub_nonneg.mpr q)]

theorem increasing (hx : 1 ≤ x) (h : x < y) (ha : 1 ≤ a) : F x a < F y a := by
  have p : 0 ≤ x-1 := by linarith
  have q : x-1 < y-1 := by linarith
  have r : 0 ≤ a-1 := by linarith
  have s := mul_le_mul_of_nonneg_left (fracRange _ r).2.2
    (sub_nonneg.mpr (fracMono p q.le))
  have d : frac (y-1) - frac (x-1) < (y-1)-(x-1) := by
    unfold frac
    have t : 1 < x*y := by nlinarith
    have : 0 < 1+(y-1) := by linarith
    field_simp
    nlinarith [mul_lt_mul_of_pos_right t (sub_pos.mpr h)]
  unfold F
  nlinarith [mul_nonneg (sub_nonneg.mpr h.le) r]

theorem leaf (x : ℝ) : F x 1 = (x+9)/10 := by simp [F,frac]; ring

theorem lower (hx : 1 ≤ x) (hy : 1 ≤ y) : (x+9)/10 ≤ F x y := by
  rcases hy.eq_or_lt with h|h
  · rw [← h,leaf]
  rw [← leaf,sym x y,sym x 1]
  exact (increasing le_rfl h hx).le

theorem good : Admissible F := by
  refine ⟨sym,fun x y hx hy => ?_⟩
  linarith [lower hx hy]

theorem largeSlope (hx : 2 ≤ x) (h : x ≤ y) (ha : 2 ≤ a) :
    (11/40)*(y-x) ≤ F y a - F x a := by
  have p : 1 ≤ x-1 := by linarith
  have q : x-1 ≤ y-1 := by linarith
  have s := mul_le_mul_of_nonneg_left (fracRange (a-1) (by linarith)).2.2
    (sub_nonneg.mpr (fracMono (by linarith : 0 ≤ x-1) q))
  unfold F
  nlinarith [fracInc p q,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha)]

theorem largeValue (hx : 2 ≤ x) (hy : 2 ≤ y) : (11/40)*(x+y+1) ≤ F x y := by
  have l : F 2 2=11/8 := by norm_num [F,frac]
  linarith [largeSlope le_rfl hx hy,largeSlope le_rfl hy (le_refl 2),sym 2 y]

def L (x y : ℝ) : ℝ := 77/40 - 11/20*(1/x + 1/y)
def U (x y : ℝ) : ℝ := 4/11*(1+1/x+1/y)

theorem twoBig (hx : 2 ≤ x) (hy : 2 ≤ y) : L x y ≤ F x y ∧ recip F x y ≤ U x y := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have aux (u : ℝ) (hu : 2 ≤ u) : 3 ≤ u+2*(1/u) := by
    have : 0 < u := by linarith
    field_simp
    nlinarith
  refine ⟨?_,?_⟩
  · unfold L
    linarith [largeValue hx hy,aux x hx, aux y hy]
  have h := largeValue hx hy
  have r : 0 < 11/40*(x+y+1) := by positivity
  refine (one_div_le_one_div_of_le r h).trans ?_
  unfold U
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ x+y-4 by linarith)
    (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))]

theorem smallValue {d : ℕ} (h : 2 ≤ d) :
    L d 1 ≤ F d 1 ∧ recip F d 1 ≤ U d 1 := by
  rcases h.eq_or_lt with rfl|h
  · norm_num [L,U,recip,F,frac]
  have p : 3 ≤ (d:ℝ) := by exact_mod_cast h
  have z : 0 < (d:ℝ) := by linarith
  unfold recip L U
  rw [leaf]
  constructor <;> field_simp <;> nlinarith

theorem point {d e : ℕ} (h : 2 ≤ d) (k : 1 ≤ e) :
    L d e ≤ F d e ∧ recip F d e ≤ U d e := by
  rcases k.eq_or_lt with rfl|k
  · simpa using smallValue h
  exact twoBig (by exact_mod_cast h) (by exact_mod_cast k)

theorem pathPoint {d e : ℕ} (h : 2 ≤ d) (k : 1 ≤ e) (p : d ≤ 2) (q : e ≤ 2) :
    L d e = F d e ∧ recip F d e = U d e := by
  interval_cases d; interval_cases e <;> norm_num [F,frac,L,U,recip]

end
end Gao
