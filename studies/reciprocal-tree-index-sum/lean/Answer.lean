import Gap
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Gao

open SimpleGraph
open scoped Classical
noncomputable section

theorem crossing :
    total F (pathGraph 4) = total F (star 4) + 9/440 := by
  obtain ⟨l,u⟩ := pathValues 4 (by decide)
  unfold total
  rw [← l,u,star,starValue sym,starValue sym.reciprocal]
  norm_num [profile,recip,F,frac]

theorem family {s : ℕ} (p : 1 ≤ s) :
    Premise F (2*s+2) ∧ (Double.tree s).IsTree ∧
    Fintype.card (Double.V s) = 2*s+2 ∧
    total F (star (2*s+2)) < total F (Double.tree s) :=
  ⟨premises _,Double.isTree s,Double.card s,sub_pos.mp (Double.violate p)⟩

theorem fails {s : ℕ} (p : 1 ≤ s) : ¬ Conclusion F (2*s+2) := by
  intro H
  obtain ⟨_,d,q,b⟩ := family p
  exact b.not_ge (H _ _ q d).2

theorem refute : ¬ Conjecture := by
  intro H
  exact fails (s:=2) (by decide) (H F good _ (premises _))

theorem refuteGlobal :
    ¬ (∀ f, Admissible f → (∀ n, Premise f n) → ∀ n, Conclusion f n) := by
  intro H
  exact fails (s:=2) (by decide) (H F good premises _)

def Works (c : ℝ) := ∀ (U : Type) [Fintype U] (T : SimpleGraph U), T.IsTree →
  total F T ≤ total F (star (Fintype.card U)) + c

theorem sharp (c : ℝ) : Works c ↔ 99/10 ≤ c := by
  constructor
  · intro H
    by_contra! d
    have p : 0 < 99/10-c := sub_pos.mpr d
    obtain ⟨s,q⟩ := exists_nat_gt (200/(99/10-c))
    have z : 200/(10+s:ℝ) < 99/10-c := by
      apply (div_lt_iff₀ (by positivity)).mpr
      have e := (div_lt_iff₀ p).mp q
      nlinarith
    have h := H _ _ (Double.isTree s)
    rw [Double.card] at h
    have b := Double.near s
    unfold Double.gap at b
    linarith
  intro e U _ T t
  linarith [universal t]

end
end Gao
