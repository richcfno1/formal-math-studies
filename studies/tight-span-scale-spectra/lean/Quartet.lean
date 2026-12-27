import Lifting
import Cherries

namespace SpanScale
noncomputable section

abbrev Four := Bool × Bool

def quartet : MatrixOn Four := fun a b => if a = b then 0 else if a.1 = b.1 then 2 else 3

theorem q_upper (a b : Four) : quartet a b ≤ 3 := by
  unfold quartet
  split_ifs <;> norm_num

theorem q_lower {a b : Four} (h : a ≠ b) : 2 ≤ quartet a b := by
  rw [quartet,ite_eq_right h]
  split <;> norm_num

theorem q_diag (a : Four) : quartet a a = 0 := ite_eq_left rfl

theorem quartet_metric : MetricLaw quartet := by
  refine ⟨⟨q_diag,?_,?_⟩,fun _ _ h => lt_of_lt_of_le (by norm_num) (q_lower h)⟩
  · intro a b
    simp only [quartet,eq_comm]
  · intro a b c
    by_cases hab : a = b
    · subst b
      rw [q_diag,zero_add]
    by_cases hbc : b = c
    · subst c
      rw [q_diag,add_zero]
    linarith [q_lower hab,q_lower hbc,q_upper a c]

theorem quartet_leaves {s : ℝ} (hs : 0 < s) : Leaves (scaled quartet s) 0 := by
  constructor
  · rintro ⟨b,c⟩
    exact ⟨(!b,c),by cases b <;> simp⟩
  intro a b c h g
  unfold scaled
  linarith [mul_le_mul_of_nonneg_left (q_upper b c) hs.le,
    mul_le_mul_of_nonneg_left (q_lower h) hs.le,mul_le_mul_of_nonneg_left (q_lower g) hs.le]

theorem quartet_value (a b : Four) (s : ℝ) (h : a ≠ b) :
    scaled quartet s a b = (if a.1 = b.1 then 2*s else 3*s) := by
  rw [scaled,quartet,ite_eq_right h]
  split <;> rw [mul_comm]

variable {I : Type} {c : I → ℝ} {H s : ℝ}

theorem spine_necessary [Fintype I] (hH : 0 < H) (hs : 0 < s)
    (hf : Embeds (spine c H) quartet s) : s ≤ H ∧ ∃ i j, |c i - c j| = s := by
  obtain ⟨x,p,hx,hp,h⟩ := (trim_iff (spine_metric c hH).1
    (scale_law quartet_metric.1 hs.le) (spine_tree c hH) (quartet_leaves hs)).mp hf
  exact cherry_gap c hs x p hx hp fun i j hne =>
    (h _ _ hne).trans (by rw [quartet_value _ _ _ hne])

def locate (i j : I) (b : Four) : I × Bool := (if b.1 then j else i,b.2)

theorem locations {i j : I} (hs : 0 < s) (he : |c i - c j| = s) {a b : Four} (h : a ≠ b) :
    locate i j a ≠ locate i j b ∧
    |c (locate i j a).1 - c (locate i j b).1| = (if a.1 = b.1 then 0 else s) := by
  have hn : i ≠ j := by
    rintro rfl
    simp only [sub_self,abs_zero] at he
    exact hs.ne he
  have hr := (abs_sub_comm (c j) (c i)).trans he
  rcases a with ⟨u,v⟩
  rcases b with ⟨w,z⟩
  cases u <;> cases w <;> simp_all [locate,hn.symm]

theorem spine_sufficient [Fintype I] (hH : 0 < H) (hs : 0 < s)
    (hm : s ≤ H) (h : ∃ i j, |c i - c j| = s) : Embeds (spine c H) quartet s := by
  obtain ⟨i,j,he⟩ := h
  apply trim_sufficient (spine_metric c hH).1 (scale_law quartet_metric.1 hs.le)
    (locate i j) (fun _ => H-s) (fun _ => sub_nonneg.mpr hm)
  intro a b hab
  obtain ⟨hn,hc⟩ := locations hs he hab
  rw [spine_edge _ hn,hc,quartet_value _ _ _ hab]
  split <;> linarith

theorem spine_test [Fintype I] (hH : 0 < H) (hs : 0 < s) :
    Embeds (spine c H) quartet s ↔ s ≤ H ∧ ∃ i j, |c i - c j| = s :=
  ⟨spine_necessary hH hs,fun h => spine_sufficient hH hs h.1 h.2⟩

end
end SpanScale
