import Noise

noncomputable section
namespace Fusion
variable {ι : Type*}

variable (G : Graph ι) (x : ι → ℝ) (i j : ι)

open Classical in
def priority : Flow ι := fun a b =>
  if x b < x a ∨ (x b = x a ∧ a = j) then G.w a b else 0

theorem priority_tight : G.tight (priority G x j) x := by
  classical
  refine ⟨⟨?_,?_⟩,fun a b h => ?_⟩
  · intro a b
    simp only [priority,Pi.zero_apply]
    split
    · exact G.pos _ _
    exact le_rfl
  · intro a b
    unfold priority
    split
    · exact le_rfl
    exact G.pos _ _
  simp [priority,h,h.asymm,h.ne']

def loss (q : Flow ι) (z : ι → ℝ) :=
  (G.w i j - q i j + q j i) * max (z i - z j) 0

theorem tie_loss {q : Flow ι} (h : G.box q) (z : ι → ℝ) :
    0 ≤ loss G i j q z ∧
    loss G i j q z ≤ (G.w i j + G.w j i) * max (z i - z j) 0 := by
  have hu := h.2 j i
  have hn : 0 ≤ q i j := h.1 i j
  exact ⟨mul_nonneg (add_nonneg (sub_nonneg.mpr (h.2 i j)) (h.1 j i)) (le_max_right ..),
    mul_le_mul_of_nonneg_right (add_le_add (sub_le_self _ hn) hu) (le_max_right ..)⟩

theorem loss_attain (hne : i ≠ j) (hx : x i = x j) (z : ι → ℝ) :
    loss G i j (priority G x j) z = (G.w i j + G.w j i) * max (z i - z j) 0 := by
  simp [loss,priority,hx,hne]

theorem aligned {q : Flow ι} (h : G.tight q x) : loss G i j q x = 0 := by
  rcases lt_or_ge (x j) (x i) with a|a
  · simp [loss,(h.2 i j a).1,(h.2 i j a).2]
  simp [loss,max_eq_right (sub_nonpos.mpr a)]

theorem paired (q : Flow ι) :
    loss G i j q x + loss G j i q x = G.lag x q i j + G.lag x q j i := by
  unfold loss Graph.lag
  rcases le_total (x j) (x i) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
  ring

theorem loss_sum [Fintype ι] (q : Flow ι) : G.slack x q = ∑ a, ∑ b, loss G a b q x := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun b _ => paired G x a b q))
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun a b => loss G b a q x),
    Finset.sum_comm (f := fun a b => G.lag x q b a)] at h
  rw [Graph.slack_eq]
  linarith only [h]

end Fusion
