import Views
import AdaptivePrice

/-! # Transferring the truncated mean before the rank estimate -/

namespace BlockBound
open Finset
noncomputable section

variable {Ω I E : Type} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype E]

theorem cap_sum {x y b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) :
    min (x+y) b ≤ min x b + min y b := by
  simp only [min_def]
  split_ifs <;> linarith

omit [Fintype I] in
theorem cap_transfer (S C : Ω → Finset I) (l r : E → Ω)
    (had : Admissible S C l r) (f : Ω → Ω → ℝ) (vis : Visible S C f)
    (L b : ℝ) (hb : 0 ≤ b) (h : ∀ x y, f x y + f y x ≤ L)
    (R : Ω → Ω → ℝ) (eq : ∀ x y, R x y = L - f x y - f y x) :
    mean (fun e => min (R (l e) (r e)) b) ≤
      mean (fun p : Ω × Ω => min (R p.1 p.2) (2*b)) := by
  obtain ⟨A,B,va,vb,pa,pb,es⟩ := split_visible S C L f vis h
  let a := fun x y => min (A x y) b
  let d := fun x y => min (B x y) b
  have ca : Visible S C a := fun x y z h h' => congrArg (fun t => min t b) (va x y z h h')
  have cd : Visible S C d := fun x y z h h' => congrArg (fun t => min t b) (vb x y z h h')
  calc
    _ ≤ mean (fun e => a (l e) (r e) + d (r e) (l e)) := by
      apply mean_le
      intro e
      rw [eq,es]
      exact cap_sum (pa _ _) (pb _ _) hb
    _ = mean (fun p : Ω × Ω => a p.1 p.2 + d p.2 p.1) := by
      rw [mean_plus,mean_plus,(had a ca).1,(had d cd).2]
      exact congrArg (_ + ·) (admissible_id S C d cd).2.symm
    _ ≤ _ := by
      apply mean_le
      intro p
      rw [eq,es,two_mul]
      exact min_add_min_le_min_add_add

end
end BlockBound
