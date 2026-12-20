import Crossing

namespace Sun
noncomputable section
open Poly
set_option maxHeartbeats 2000000

theorem cut1 : Cut 1 5 9 := by
  convert root (a:=14216) (by decide) [84112,216390,316776,288570,166356,57532,9344]
    [504,432,48] 1 ?_ 4 8 (by norm_num) (by norm_num) (by norm_num [sep,val])
    (by norm_num [sep,val]) using 1
  · norm_num
  · norm_num
  intro t
  unfold gap
  rw [row_ok _ 1 (by decide) (by decide),row_ok _ 2 (by decide) (by decide),
      row_ok _ 3 (by decide) (by decide),row_ok _ 4 (by decide) (by decide)]
  norm_num [sep,row,val]
  ring

theorem cut2 : Cut 2 2 3 := by
  convert root (a:=531104) (by decide) [3850624,12164456,21396576,21290356,8010776]
    [8514312,16035712,13166252,6804568,2360576,546688,80072,6512,208]
    2 ?_ 1 2 (by norm_num) (by norm_num) (by norm_num [sep,val])
    (by norm_num [sep,val]) using 1
  · norm_num
  · norm_num
  intro t
  unfold gap
  rw [row_ok _ 2 (by decide) (by decide),row_ok _ 3 (by decide) (by decide),
      row_ok _ 4 (by decide) (by decide),row_ok _ 5 (by decide) (by decide)]
  norm_num [sep,row,val]
  ring

theorem cut3 : Cut 3 (33/32) (17/16) := by
  convert root (a:=4623352) (by decide) []
    [31387792,592178198,3292628136,10487334590,22508074780,35027885844,
      41144536192,37340770628,26530369432,14843907024,6539531232,2255277912,
      601497456,121591056,18043648,1864144,121184,3808]
    3 ?_ (1/32) (1/16) (by norm_num) (by norm_num) (by norm_num [sep,val])
    (by norm_num [sep,val]) using 1
  · norm_num
  · norm_num
  intro t
  unfold gap
  rw [row_ok _ 3 (by decide) (by decide),row_ok _ 4 (by decide) (by decide),
      row_ok _ 5 (by decide) (by decide),row_ok _ 6 (by decide) (by decide)]
  norm_num [sep,row,val]
  ring

theorem classification :
    Cut 1 5 9 ∧ Cut 2 2 3 ∧ Cut 3 (33/32) (17/16) ∧
    ∀ x : ℝ, 1 ≤ x → ∀ n : ℕ, 4 ≤ n → 0 < gap x n := by
  refine ⟨cut1, cut2, cut3, ?_⟩
  intro x hx n hn
  rw [gap_id hx n (by omega)]
  exact mul_pos (sub_pos.mpr (strict_log hx n hn))
    (mul_pos (mul_pos (R_pos hx n (by omega)) (pow_pos (R_pos hx _ (by omega)) _))
      (R_pos hx _ (by omega)))

end
end Sun
