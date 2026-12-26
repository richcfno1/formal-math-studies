import Population

/-! The number of represented voters has a gap above its minimum.
This excludes the trivial operation of adding blank ballots. -/

namespace Approval
open Finset
noncomputable section

variable {C V : Type} [DecidableEq C] [Fintype V]
variable {A : V → Finset C} {W U : Finset C} {j : C} {r d t : ℕ}

def represented (A : V → Finset C) (W : Finset C) : ℕ :=
  (univ.filter fun v => 0 < count W (A v)).card

theorem Extremal.represented_mass (e : Extremal A W U r d) (hj : j ∈ U \ W) :
    (represented A W : ℝ) = (W.card + 1 : ℝ) * mass A W j := by
  rw [e.mass_identity hj, represented, ← sum_boole]
  apply sum_congr rfl
  intro v _
  by_cases hv : j ∈ A v
  · simp only [weight, hv, (e.fan hj hv).1, ite_true, harm]
    field_simp
  have hs := e.nonfan hj hv
  rcases (show count W (A v) = 0 ∨ count W (A v) = 1 by omega) with h | h <;>
    simp [h, hv, weight]

theorem Extremal.min_weight (e : Extremal A W U r d) (hj : j ∈ U \ W)
    (ht : d+r < cutoff r t) (v : V) : harm t ≤ weight A W j v := by
  unfold weight
  split
  next hv =>
    have h := e.fan hj hv
    have hle := (cutoff_strict r).lt_iff_lt.mp ((h.2.2.1.1 h.1).trans_lt ht)
    exact harm_regular.2.2 (by omega)
  exact harm_regular.le_one _

theorem Extremal.mass_gap (e : Extremal A W U r d) (hj : j ∈ U \ W)
    (ht : d+r < cutoff r t) (hm : 1 < mass A W j) :
    1 + harm t ≤ mass A W j := by
  classical
  obtain ⟨i,hi,u,hu,hu'⟩ := e.private_exists hj
  have h : weight A W j u = 1 := ite_eq_right fun h => hu' (mem_fans.mpr h)
  have he : (∑ v ∈ (fans A i).erase u, weight A W j v) + 1 = mass A W j := by
    rw [← e.equal_mass hj hi, ← sum_erase_add _ _ hu, h]
  have hn : ((fans A i).erase u).Nonempty := by
    by_contra! hh
    rw [hh, sum_empty, zero_add] at he
    exact hm.ne he
  obtain ⟨v,hv⟩ := hn
  have hs := single_le_sum (f := weight A W j) (fun x _ => (weight_pos A W j x).le) hv
  linarith only [he, hs, e.min_weight hj ht v]

theorem Extremal.gap (e : Extremal A W U r d) (ht : d+r < cutoff r t) :
    represented A W = W.card + 1 ∨
    (W.card + 1) * (t+2) ≤ represented A W * (t+1) := by
  obtain ⟨j,hj⟩ := card_pos.mp (e.shape.right.symm ▸ e.dist : 0 < (U \ W).card)
  have he := e.represented_mass hj
  rcases (e.mass_lower hj).eq_or_lt with h | h
  · rw [← h, mul_one] at he
    exact Or.inl (by exact_mod_cast he)
  right
  have hs := e.mass_gap hj ht h
  have hr : (t : ℝ) + 2 ≤ mass A W j * (t+1 : ℝ) := by
    rw [harm] at hs
    field_simp at hs
    linarith
  have hx : (W.card + 1 : ℝ) * (t+2 : ℝ) ≤ represented A W * (t+1 : ℝ) := by
    rw [he, mul_assoc]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  exact_mod_cast hx

end
end Approval
