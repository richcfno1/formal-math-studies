import Local
import Mathlib.Tactic.FinCases

/-! # The square alone can be misleading, in the smallest possible dimension -/
namespace Projective
open Matrix Finset

noncomputable def exampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![27,15,36; 15,75,20; 36,20,16]

theorem example_rank : exampleMatrix.rank = 3 := by
  have h : exampleMatrix.det = -57600 := by
    rw [det_fin_three]
    norm_num [exampleMatrix]
  rw [Matrix.rank_of_det_ne_zero (by rw [h]; norm_num),Fintype.card_fin]

set_option maxHeartbeats 1200000 in
theorem example_cap : Cap exampleMatrix (1/2) := by
  refine ⟨?_,by norm_num,by norm_num,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [exampleMatrix]
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [gap,exampleMatrix]

theorem example_square : Exact (exampleMatrix^2) ((1/2)^2) := by
  have ha : Interior (1/2) := by norm_num [Interior]
  rw [sq,sq,exact_product_iff ha ha example_cap example_cap]
  let u : Fin 3 → ℝ := ![30,50,40]
  let x : Fin 3 → ℝ := ![1,-1,1]
  have hs : Split x := by
    refine ⟨?_,⟨0,by simp [x]⟩,⟨1,by simp [x]⟩⟩
    intro i
    fin_cases i <;> simp [x]
  have hu : ∀ i, 0 < u i := by intro i; fin_cases i <;> norm_num [u]
  refine ⟨0,1,0,1,3/5,3/5,u,u,x,⟨by norm_num,hu,sign_box hs.1,?_,?_⟩,
    ⟨by norm_num,hu,sign_box hs.1,?_,?_⟩,hs,?_⟩
  all_goals first
    | intro i; fin_cases i <;> norm_num [u,x,exampleMatrix]
    | norm_num [moment,link,Fin.sum_univ_succ,u,x]

theorem square_only :
    tau exampleMatrix = 1/2 ∧ tau (exampleMatrix^2) = 1/4 ∧
    ∀ n : ℕ, tau (exampleMatrix^(n+3)) < (1/2)^(n+3) := by
  have ha : Interior (1/2) := by norm_num [Interior]
  refine ⟨(tau_eq example_cap).mpr ⟨0,1,0,1,by norm_num [gap,exampleMatrix]⟩,
    (exact_unique (tau_exact example_square.1.1) example_square).trans (by norm_num),?_⟩
  intro n
  have hc := power_cap ha example_cap (n+2)
  apply lt_of_le_of_ne (exact_le (tau_exact hc.1) hc)
  intro he
  have h := ((square_rank_test ha example_cap n).mp he).2
  rw [example_rank] at h
  omega

theorem small_dimension {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {D : Matrix I I ℝ} (hc : Fintype.card I ≤ 2) (h : Positive D) (hp : 0 < tau D)
    (hs : tau (D^2) = tau D^2) (n : ℕ) : tau (D^(n+1)) = tau D^(n+1) := by
  have hd := (tau_exact h).1
  have ha : Interior (tau D) := ⟨hp,hd.2.2.1⟩
  exact (all_or_strict h hp 0).mp
    ((square_rank_test ha hd 0).mpr ⟨hs,D.rank_le_card_width.trans hc⟩) n

end Projective
