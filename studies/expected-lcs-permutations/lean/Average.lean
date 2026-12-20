import Law
import Orders

namespace Permutations

theorem size_seeds : Fintype.card Seed = 127 * (128 * 128) := by
  simp [Seed, F, Mask, ZMod.card, Fintype.card_prod]

def extra (z w : Seed) : ℕ :=
  if z.1 = w.1 then capacity z.2.1 w.2.1 * (127 * capacity z.2.2 w.2.2) else 0

theorem charge (z w : Seed) : lcs (word z) (word w) ≤ 512 + extra z w := by
  by_cases d : z.1 = w.1
  · obtain ⟨t,u,v⟩ := z
    obtain ⟨s,a,b⟩ := w
    change t = s at d
    subst s
    simpa only [extra, ite_true] using
      (same_site t u v a b).trans (Nat.le_add_left _ 512)
  · exact (distinct_sites z w d).trans (Nat.le_add_right _ _)

theorem sum_extra (z : Seed) :
    ∑ w : Seed, extra z w = 3^7 * (127 * 3^7) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single z.1]
  · rw [Fintype.sum_prod_type]
    simp only [extra, ite_true, ← Finset.mul_sum, mask_sum, ← Finset.sum_mul]
  · intro s _ d
    simp [extra, Ne.symm d]
  · simp

theorem combine {A : Type} [Fintype A] (f g : A → ℕ) (h : ∀ w, f w ≤ 512 + g w)
    (size : Fintype.card A = 127 * (128 * 128))
    (total : ∑ w, g w = 3^7 * (127 * 3^7)) :
    ∑ w, f w ≤ 804 * Fintype.card A := by
  have h' := Finset.sum_le_sum (s := Finset.univ) (fun w _ => h w)
  rw [Finset.sum_add_distrib, total, Finset.sum_const, Finset.card_univ,
    smul_eq_mul,size] at h'
  rw [size]
  exact h'.trans (by decide)

theorem row_bound (z : Seed) :
    ∑ w : Seed, lcs (word z) (word w) ≤ 804 * Fintype.card Seed :=
  combine (fun w => lcs (word z) (word w)) (extra z) (charge z) size_seeds (sum_extra z)

noncomputable def witness : Perm N → ℝ := law word

theorem witness_probability : Probability witness := normalized word

theorem small_expected : expected witness ≤ 804 := by
  exact (by_rows word row_bound).trans (by norm_num)

theorem sqrt_bound : (804 : ℝ) < Real.sqrt N := by
  rw [Real.lt_sqrt (show (0 : ℝ) ≤ 804 by norm_num)]
  norm_num [N]

theorem failure_at {n : ℕ} (hn : 0 < n) (p : Perm n → ℝ) (hp : Probability p)
    (h : expected p ≤ 804) (h' : (804 : ℝ) < Real.sqrt n) : ¬ Conjecture := by
  intro hc
  exact (lt_of_le_of_lt h h').not_ge (hc n hn p hp)

theorem conjecture9_false : ¬ Conjecture :=
  failure_at (n := N) (by decide) witness witness_probability small_expected sqrt_bound

end Permutations
