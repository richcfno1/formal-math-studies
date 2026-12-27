import Mix

/-!
# Recovering a mechanical schedule

At a maximum of prefix discrepancy, all balanced forward windows
must round down. This identifies the entire gap vector.
-/

namespace Season
open Finset
noncomputable section

variable {m : ℕ} [NeZero m] {n k a b s : ℕ} {i j : ZMod m}
  {g h : ZMod m → ℕ} {r A t : ℝ}

omit [NeZero m] in
theorem rotation_symm (hs : Rotation g h) : Rotation h g := by
  obtain ⟨j,hj⟩ := hs
  refine ⟨-j,fun i => ?_⟩
  simp [hj]

theorem rotation_smooth (hs : Rotation g h) : Smoother g h := by
  obtain ⟨j,hj⟩ := hs
  refine ⟨fun i => if i=j then 1 else 0,⟨fun _ => ?_,?_⟩,fun i => ?_⟩
  · dsimp only
    split <;> simp
  · simp
  · simp [mixture,hj]

omit [NeZero m] in
theorem lag_join (g : ZMod m → ℕ) (a b : ℕ) :
    lag g 0 (a+b) = lag g 0 a + lag g a b := by
  simp only [lag,sum_range_add,Nat.cast_add,zero_add]

def discrepancy (g : ZMod m → ℕ) (n k : ℕ) : ℤ := ↑(m*lag g 0 k) - ↑(k*n)

theorem discrepancy_period (hg : Timing g n) (k : ℕ) :
    discrepancy g n (m+k) = discrepancy g n k := by
  rw [discrepancy,discrepancy,lag_join,lag_period hg,ZMod.natCast_self]
  push_cast
  ring

theorem max_discrepancy (hg : Timing g n) :
    ∃ i : ZMod m, ∀ k, k ≤ m → lag g i k ≤ k*n/m := by
  obtain ⟨a,ha,h⟩ := exists_max_image (range m) (discrepancy g n)
    (nonempty_range_iff.mpr (NeZero.ne m))
  have ha' := mem_range.mp ha
  refine ⟨a,fun k hk => ?_⟩
  have h₀ : discrepancy g n (a+k) ≤ discrepancy g n a := by
    by_cases hu : a+k<m
    · exact h _ (mem_range.mpr hu)
    · rw [← Nat.add_sub_of_le (Nat.le_of_not_gt hu),discrepancy_period hg]
      exact h _ (mem_range.mpr (by omega))
  rw [discrepancy,discrepancy,lag_join,mul_add,add_mul] at h₀
  rw [Nat.le_div_iff_mul_le (NeZero.pos m),mul_comm]
  omega

theorem balanced_phase (hg : Timing g n) (he : Evenly g n) :
    ∃ i : ZMod m, ∀ k, k ≤ m → lag g i k = k*n/m := by
  obtain ⟨i,hi⟩ := max_discrepancy hg
  refine ⟨i,fun k hk => ?_⟩
  rcases hk.eq_or_lt with rfl|hk
  · rw [lag_period hg,Nat.mul_div_cancel_left _ (NeZero.pos k)]
  · have ht := hi k hk.le
    rcases he i k hk with hu|hu <;> omega

omit [NeZero m] in
theorem lag_last (g : ZMod m → ℕ) (i : ZMod m) (k : ℕ) :
    lag g i (k+1) = lag g i k + g (i+k) := by
  rw [lag,lag,sum_range_succ]

theorem balanced_rotation (hg : Timing g n) (he : Evenly g n) :
    Rotation g (mechanical m n) := by
  obtain ⟨i,hi⟩ := balanced_phase hg he
  refine ⟨i,fun j => ?_⟩
  have hu := ZMod.val_lt (j-i)
  have hf := hi ((j-i).val+1) hu
  rw [lag_last,hi _ hu.le,ZMod.natCast_zmod_val,add_sub_cancel] at hf
  rw [mechanical]
  omega

omit [NeZero m] in
theorem rotation_even (he : Rotation g h) (hh : Evenly h n) : Evenly g n := by
  obtain ⟨j,hj⟩ := he
  intro i k hk
  have hv : lag g i k = lag h (i-j) k := by
    simp only [lag,hj,sub_add_eq_add_sub]
  rw [hv]
  exact hh _ _ hk

theorem balanced_iff (hg : Timing g n) :
    Evenly g n ↔ Rotation g (mechanical m n) :=
  ⟨balanced_rotation hg,fun he => rotation_even he (mechanical_even m n)⟩


end
end Season
