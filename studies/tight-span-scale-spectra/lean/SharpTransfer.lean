import Transfer
import Quartet

namespace SpanScale
noncomputable section

def square : MatrixOn Four := fun a b => if a = b then 0 else if a.1 = b.1 then 4 else 2
def star4 := spine (fun _ : Bool => (0 : ℝ)) (3/2)

theorem square_metric : MetricLaw square := by
  have diag (a : Four) : square a a = 0 := ite_eq_left rfl
  have lo (a b : Four) (h : a ≠ b) : 2 ≤ square a b := by
    rw [square,ite_eq_right h]
    split <;> norm_num
  refine ⟨⟨diag,?_,?_⟩,fun a b h => lt_of_lt_of_le (by norm_num) (lo a b h)⟩
  · intro a b
    simp only [square,eq_comm]
  · intro a b c
    by_cases hab : a = b
    · subst b
      rw [diag,zero_add]
    by_cases hbc : b = c
    · subst c
      rw [diag,add_zero]
    have hh : square a c ≤ 4 := by unfold square; split_ifs <;> norm_num
    linarith [lo a b hab,lo b c hbc]

theorem collapsed_metric : MetricLaw star4 ∧ TreeLaw star4 :=
  ⟨spine_metric _ (by norm_num),spine_tree _ (by norm_num)⟩

theorem host_change (a b : Four) :
    star4 a b ≤ square a b + 1 ∧ square a b ≤ star4 a b + 1 := by
  by_cases h : a = b
  · subst b
    rw [collapsed_metric.1.1.diag,square_metric.1.diag]
    norm_num
  rw [star4,spine_edge _ h,square,ite_eq_right h]
  split <;> norm_num

/-- Unit changes in the input distances may require two units of slack,
even if only four points are requested. -/
theorem sharp_transfer (e : ℝ) :
    Fits star4 (fun i j => square i j - e) square ↔ 2 ≤ e := by
  constructor
  · intro h
    have ht : Thin star4 0 := by simpa [Thin,TreeLaw] using collapsed_metric.2
    have H := four_obstruction ht h (false,false) (false,true) (true,false) (true,true)
    norm_num [square] at H
    linarith
  · intro he
    have h := transfer square_metric.1 collapsed_metric.1.1 square_metric.1 id
      (fun i j => (host_change i j).1) (fun i j => (host_change i j).2)
      (canonical square_metric.1)
    exact monotone (fun i j => by linarith) h

end
end SpanScale
