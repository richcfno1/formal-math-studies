import Denominators

noncomputable section
namespace ExtendedBell
open Finset


open scoped Classical

def Natural : Prop := (∀ K : Params, Whole (B K)) ∧ Function.Injective B
def blocks (K : Params) : Prop := ∃ d : Multiset ℕ, (d.map Multiset.range).sum = K
def preserved (K : Params) : ℕ → ℚ := if blocks K then B K else corrected K

variable {K L : Params}

theorem integer_iff (K : Params) (n : ℕ) :
    IntegerAt (B K n) ↔ ∃ z : ℤ, B K n = (z:ℚ) := by
  constructor
  · rintro ⟨m,e⟩
    exact ⟨m,by simpa using e⟩
  rintro ⟨z,e⟩
  have t : 0 ≤ z := by exact_mod_cast (show (0:ℚ) ≤ z by rw [← e]; exact (B_pos _ _).le)
  exact ⟨z.toNat,by rw [e,← Int.cast_natCast,Int.toNat_of_nonneg t]⟩

theorem two : B (Multiset.replicate 1 1) 2 = 5/2 := by
  rw [second_formula,Multiset.replicate_succ,Multiset.replicate_zero,one_cons,Q_empty,rise_cons]
  norm_num [rise]

theorem refuted : ¬Natural := by
  intro h
  exact absurd ((repeated_iff 1 1).mp (h.1 _)) (by decide)

theorem blocks.interval (m : ℕ) : blocks (Multiset.range m) := ⟨{m},by simp⟩

theorem blocks.add (u : blocks K) (v : blocks L) : blocks (K+L) := by
  obtain ⟨d,rfl⟩ := u
  obtain ⟨e,rfl⟩ := v
  exact ⟨d+e,by simp⟩

theorem blocks.ones (r : ℕ) : blocks (Multiset.replicate r 0) := by
  induction r with
  | zero => exact ⟨0,by simp⟩
  | succ n ih => simpa [Multiset.replicate_succ,Multiset.range_succ] using (interval 1).add ih

theorem blocks.A061683 : blocks (pair 0 1) := by
  rw [pair,Multiset.cons_swap]
  simpa [Multiset.range_succ] using interval 2

theorem blocks.factorial (u : blocks K) : Factorial (Q K) := by
  obtain ⟨d,rfl⟩ := u
  induction d using Multiset.induction_on with
  | empty => intro a b; simp [Q_empty]
  | cons a d ih =>
    rw [Multiset.map_cons,Multiset.sum_cons]
    exact repeated (Factorial.box a) ih

theorem A061683 : Whole (B (pair 0 1)) := integral blocks.A061683.factorial

theorem unchanged (h : blocks K) : preserved K = B K := ite_eq_left h

theorem preserved_integral (K : Params) : Whole (preserved K) := by
  by_cases h : blocks K
  · rw [unchanged h]
    exact integral h.factorial
  rw [preserved,ite_eq_right h]
  exact corrected_integral _

theorem identified (h : ¬blocks K) : 1 < corrected K 1 := by
  have t : K.sum ≠ 0 := by
    intro e
    have w := Multiset.eq_replicate_card.mpr (Multiset.sum_eq_zero_iff.mp e)
    exact h (w.symm ▸ blocks.ones _)
  rw [corrected_first]
  exact_mod_cast (show 1 < (K.sum+1).factorial from
    (Nat.factorial_lt (show 0 < 1 by decide)).mpr (by omega))

theorem preserved_distinct : Function.Injective preserved := by
  intro K L e
  unfold preserved at e
  split_ifs at e with h u u
  · exact distinct e
  · have t := congrFun e 1
    rw [first] at t
    exact absurd t (identified u).ne
  · have t := congrFun e 1
    rw [first] at t
    exact absurd t.symm (identified h).ne
  exact corrected_distinct e

end ExtendedBell
