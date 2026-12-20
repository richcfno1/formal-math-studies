import Double

namespace Gao

open SimpleGraph
open scoped Classical
noncomputable section

namespace Double

def gap (s : ℕ) := total F (tree s) - total F (star (2*s+2))

theorem base (f : Weight) (hf : Sym f) (s : ℕ) :
    ti f (star (2*s+2)) = (2*s+1:ℝ) * f (2*s+1:ℝ) 1 := by
  rw [star,starValue hf,show 2*s+2-1=2*s+1 by omega]
  push_cast
  rfl

theorem loss (s : ℕ) :
    ti F (tree s) - ti F (star (2*s+2)) = -(frac s)^2/10 := by
  rw [value sym,base F sym,leaf,leaf]
  unfold F
  rw [add_sub_cancel_right]
  ring

theorem formula (s : ℕ) :
    gap s = -(frac s)^2/10 + 20*s/(10+s) + 1/F (s+1) (s+1) - 10*(2*s+1)/(10+2*s) := by
  unfold gap total
  rw [value sym.reciprocal,base _ sym.reciprocal]
  unfold recip
  rw [leaf,leaf,div_div_eq_mul_div,div_div_eq_mul_div]
  rw [sub_eq_iff_eq_add.mp (loss s)]
  ring

theorem simple (s : ℕ) : 0 < 1/F (s+1) (s+1) :=
  one_div_pos.mpr (good.2 _ _ (by simp) (by simp))

theorem reserve (s : ℕ) : -(1/10) ≤ -(frac s)^2/10 := by
  obtain ⟨a,_,b⟩ := fracRange s (by positivity)
  nlinarith

theorem violate {s : ℕ} (h : 1 ≤ s) : 0 < gap s := by
  rw [formula]
  by_cases u : s ≤ 2
  · interval_cases s <;> norm_num [F,frac]
  have t : 3 ≤ (s:ℝ) := by exact_mod_cast (by omega : 3 ≤ s)
  have l : 1/10 < 20*s/(10+s:ℝ) - 10*(2*s+1)/(10+2*s) := by
    field_simp
    nlinarith
  linarith [simple s,reserve s]

theorem near (s : ℕ) : 99/10 - 200/(10+s:ℝ) < gap s := by
  rw [formula]
  have p : 20*(s:ℝ)/(10+s)=20-200/(10+s) := by field_simp; ring
  have q : 10*(2*s+1)/(10+2*s:ℝ) < 10 := by field_simp; linarith
  linarith [simple s,reserve s]

end Double

end
end Gao
