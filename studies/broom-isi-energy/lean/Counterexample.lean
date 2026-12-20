import Intervals

/-! The strict reverse inequality contradicts even weak monotonicity. -/
namespace ISI
open Finset Matrix
open scoped Classical
noncomputable section

theorem bounds₂ : 46491/1000 ≤ energy 5 5 2 ∧ energy 5 5 2 ≤ 46506/1000 := by
  obtain ⟨p,l,r⟩ := bounds2pos
  obtain ⟨q,x,y⟩ := bounds2neg
  rw [energy,actual₂,(combine 2 p q).2]
  constructor <;> linarith

theorem bounds₃ : 46244/1000 ≤ energy 5 4 3 ∧ energy 5 4 3 ≤ 46264/1000 := by
  obtain ⟨p,l,r⟩ := bounds3pos
  obtain ⟨q,x,y⟩ := bounds3neg
  rw [energy,actual₃,(combine 3 p q).2]
  constructor <;> linarith

theorem multiplicities :
    (mat 5 5 2).charpoly.roots.card = 35 ∧ (mat 5 4 3).charpoly.roots.card = 35 := by
  obtain ⟨a,_⟩ := bounds2pos
  obtain ⟨b,_⟩ := bounds2neg
  obtain ⟨c,_⟩ := bounds3pos
  obtain ⟨d,_⟩ := bounds3neg
  rw [actual₂,actual₃]
  exact ⟨(combine 2 a b).1,(combine 3 c d).1⟩

theorem reverse_gap : 227/1000 ≤ energy 5 5 2 - energy 5 4 3 := by
  linarith [bounds₂.1,bounds₃.2]

theorem witness : energy 5 (6-2) (1+2) < energy 5 (6-1) (1+1) := by
  change energy 5 4 3 < energy 5 5 2
  linarith [reverse_gap]

def Monotonicity (R : ℝ → ℝ → Prop) :=
  ∀ q a t : ℕ, 3 ≤ q → 2 ≤ a → 1 ≤ t →
    ∀ k l : ℕ, 1 ≤ k → k < l → l < a →
      R (energy q (a-k) (t+k)) (energy q (a-l) (t+l))

theorem counterexample : ¬ Monotonicity (· ≤ ·) := by
  intro h
  exact not_le_of_gt witness (h 5 6 1 (by decide) (by decide) (by decide)
    1 2 (by decide) (by decide) (by decide))

theorem strict_counterexample : ¬ Monotonicity (· < ·) := by
  intro h
  exact not_lt_of_ge witness.le (h 5 6 1 (by decide) (by decide) (by decide)
    1 2 (by decide) (by decide) (by decide))

end
end ISI
