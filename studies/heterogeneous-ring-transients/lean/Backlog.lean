import Dynamics
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

/-! The backward potential and the shortest block on which it is earned. -/

noncomputable section
namespace Traffic

open Classical

variable {s v : ℤ → ℝ} {c δ : ℝ} {n : ℕ}

def block (s : ℤ → ℝ) (c : ℝ) (y : ℤ) (k : ℕ) : ℝ :=
  drift s c (y-k) k

theorem block_add (s : ℤ → ℝ) (c : ℝ) (y : ℤ) (k l : ℕ) :
    block s c y (k+l) = block s c y k + block s c (y-k) l := by
  unfold block
  rw [Nat.add_comm, drift_add, show y - ((l+k : ℕ) : ℤ) + l = y-k by omega,
    show y - ((l+k : ℕ) : ℤ) = y-k-l by omega, add_comm]

theorem block_step (s : ℤ → ℝ) (c : ℝ) (i : ℤ) (k : ℕ) :
    block s c (i+1) (k+1) = block s c i k + (s i - c) := by
  unfold block
  rw [drift, show i + 1 - ((k+1 : ℕ) : ℤ) = i-k by omega, sub_add_cancel]

def peak (s : ℤ → ℝ) (c : ℝ) (n : ℕ) (y : ℤ) : ℝ :=
  (Finset.range (n-1+1)).sup' (Finset.nonempty_range_iff.mpr (by omega)) (block s c y)

theorem peak_hit (s : ℤ → ℝ) (c : ℝ) (n : ℕ) (y : ℤ) :
    ∃ k, k ≤ n-1 ∧ block s c y k = peak s c n y := by
  obtain ⟨k, hk, e⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (n-1+1))
    (Finset.nonempty_range_iff.mpr (by omega)) (block s c y)
  exact ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk), e.symm⟩

def age (s : ℤ → ℝ) (c : ℝ) (n : ℕ) (y : ℤ) : ℕ := Nat.find (peak_hit s c n y)

theorem age_spec (s : ℤ → ℝ) (c : ℝ) (n : ℕ) (y : ℤ) :
    age s c n y ≤ n-1 ∧ block s c y (age s c n y) = peak s c n y :=
  Nat.find_spec (peak_hit s c n y)

theorem age_min {y : ℤ} {k : ℕ} (h : block s c y k = peak s c n y) : age s c n y ≤ k := by
  by_cases a : k ≤ n-1
  · exact Nat.find_min' (peak_hit s c n y) ⟨a, h⟩
  · exact (age_spec s c n y).1.trans (le_of_not_ge a)

theorem short_le_peak (s : ℤ → ℝ) (c : ℝ) (n : ℕ) (y : ℤ) {k : ℕ} (h : k ≤ n-1) :
    block s c y k ≤ peak s c n y :=
  Finset.le_sup' (block s c y) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem peak_nonneg (s : ℤ → ℝ) (c : ℝ) (n : ℕ) (y : ℤ) : 0 ≤ peak s c n y := by
  simpa [block, drift] using short_le_peak s c n y (Nat.zero_le _)

theorem age_zero (s : ℤ → ℝ) (c : ℝ) (n : ℕ) (y : ℤ) :
    age s c n y = 0 ↔ peak s c n y = 0 := by
  constructor
  · intro h
    simpa [h, block, drift] using (age_spec s c n y).2.symm
  · intro h
    exact Nat.eq_zero_of_le_zero (age_min (by rw [h]; rfl))

theorem block_le (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0) (y : ℤ) (k : ℕ) :
    block s c y k ≤ peak s c n y := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k < n
    · exact short_le_peak _ _ _ _ (by omega)
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h)
    rw [block_add, show block s c (y-l) n = δ from hs _]
    exact (add_le_of_nonpos_right hδ).trans (ih l (by omega))

theorem peak_reset (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0) (y : ℤ) :
    peak s c n (y - age s c n y) = 0 := by
  obtain ⟨l, _, he⟩ := peak_hit s c n (y - age s c n y)
  have h := block_le hn hs hδ y (age s c n y + l)
  rw [block_add, he, (age_spec s c n y).2] at h
  exact le_antisymm (by linarith) (peak_nonneg _ _ _ _)

theorem peak_step (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0) (i : ℤ) :
    peak s c n (i+1) = max 0 (peak s c n i + (s i - c)) := by
  apply le_antisymm
  · obtain ⟨k, _, e⟩ := peak_hit s c n (i+1)
    rw [← e]
    cases k with
    | zero => exact le_max_left _ _
    | succ k =>
      rw [block_step]
      exact (add_le_add_left (block_le hn hs hδ i k) _).trans (le_max_right _ _)
  · refine max_le (peak_nonneg _ _ _ _) ?_
    have a := block_le hn hs hδ (i+1) (age s c n i + 1)
    rwa [block_step, (age_spec _ _ _ _).2] at a

theorem peak_cyclic (hn : 0 < n) (hs : Loop s c n δ) (hδ : δ ≤ 0) :
    Cyclic (peak s c n) n := by
  have a (y : ℤ) (k : ℕ) : block s c (y+n) k = block s c y k := by
    induction k generalizing y with
    | zero => rfl
    | succ k ih =>
      obtain ⟨i, rfl⟩ : ∃ i, y = i+1 := ⟨y-1, by omega⟩
      rw [show i + 1 + n = i + n + 1 by omega, block_step, block_step, ih,
        ((loop_iff _ _ _ _).mp hs).1]
  intro i
  apply le_antisymm
  · obtain ⟨k, _, e⟩ := peak_hit s c n (i+n)
    rw [← e, a]
    exact block_le hn hs hδ _ _
  · obtain ⟨k, _, e⟩ := peak_hit s c n i
    rw [← e, ← a]
    exact block_le hn hs hδ _ _

end Traffic
