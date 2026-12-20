import Handle
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Floor

namespace Harmonic

open SimpleGraph
open scoped Classical

theorem counterexample : ¬ Conjectured := by
  intro h
  obtain ⟨a,b,c⟩ := Broom.counter (s:=2) le_rfl
  exact c.not_ge (h _ _ a _ b)

theorem starCounter {s : ℕ} (p : 2 ≤ s) :
    (Star.tree s).IsTree ∧ Minimum (Star.tree s) 2 ∧
    index (Star.tree s) < proposed (Fintype.card (Star.V s)) 2 := by
  have a : 2 ≤ (s:ℚ) := by exact_mod_cast p
  have z : 0 < (s:ℚ) := by linarith
  refine ⟨Star.isTree s,Star.number (by omega),?_⟩
  apply sub_pos.mp
  rw [Star.exactGap (by omega)]
  field_simp
  nlinarith

def Works (c : ℚ) := ∀ (U : Type) [Fintype U] (T : SimpleGraph U) (_ : T.IsTree)
  (t : ℕ), Minimum T t → proposed (Fintype.card U) t - c ≤ index T

theorem sharp (c : ℚ) : Works c ↔ 7/12 ≤ c := by
  constructor
  · intro h
    by_contra! d
    have p : 0 < 7/12-c := sub_pos.mpr d
    obtain ⟨s,q⟩ := exists_nat_gt (3/(7/12-c))
    have a : 0 < (s:ℚ) := (by positivity : 0 < 3/(7/12-c)).trans q
    have b : 1 ≤ s := by exact_mod_cast a
    have g := h _ _ (Star.isTree _) _ (Star.number b)
    have l : 3/((s:ℚ)*(s+1)) < 7/12-c := by
      apply (div_lt_iff₀ (by positivity)).mpr
      rw [mul_comm]
      exact ((div_lt_iff₀ p).mp q).trans_le (mul_le_mul_of_nonneg_right (by nlinarith) p.le)
    linarith [Star.exactGap b]
  intro q V _ G h t p
  have ⟨a,b⟩ := sizes h p
  have a' : 2 ≤ (Fintype.card V:ℚ) := by exact_mod_cast a.trans b
  have e : 0 < (Fintype.card V:ℚ)-1 := by linarith
  have f : 0 ≤ 3/(((Fintype.card V:ℚ)-1)*Fintype.card V) := by positivity
  linarith [corrected h p]

end Harmonic
