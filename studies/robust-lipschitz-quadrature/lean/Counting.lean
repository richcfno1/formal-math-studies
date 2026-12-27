import Lower

/-! Count skipped predecessors. Removing a last vertex of a longest run
preserves every predecessor chain needed by the remaining vertices. -/
open Finset
noncomputable section
namespace Robust
variable {n : ℕ} [NeZero n] {D U : Finset (ZMod n)} {d : ℕ}

theorem age_back (hD : D ≠ univ) {i : ZMod n} (hi : i ∈ D) :
    age D i = age D (i-1) + 1 := by
  have he := age_step hD (i := i-1) (by rwa [sub_add_cancel])
  rwa [sub_add_cancel] at he

theorem run_count (hD : D ≠ univ) (hs : U ⊆ D)
    (hc : ∀ i ∈ U, i-1 ∈ D → i-1 ∈ U) :
    (∀ i ∈ U, age D i ≤ U.card) ∧
    2 * (∑ i ∈ U, age D i) ≤ U.card * (U.card + 1) ∧
    (U.Nonempty → U.card * (U.card + 1) ≤ 2 * (∑ i ∈ U, age D i) →
      ∃ i ∈ U, age D i = U.card) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hu
    · simp
    obtain ⟨i, hi, hmax⟩ := U.exists_max_image (age D) hu
    have hpred (j) (hj : j ∈ U) (h : j-1 ∈ D) : j-1 ∈ U.erase i := by
      refine mem_erase.mpr ⟨?_, hc _ hj h⟩
      intro he
      have hstep := age_back hD (hs hj)
      rw [he] at hstep
      have := hmax j hj
      omega
    obtain ⟨hb, ht, _⟩ := ih _ (erase_ssubset hi) ((erase_subset _ _).trans hs)
      (fun j hj => hpred j (mem_erase.mp hj).2)
    have he := card_erase_add_one hi
    have hstep := age_back hD (hs hi)
    have hle : age D i ≤ U.card := by
      by_cases h : i-1 ∈ D
      · have := hb _ (hpred i hi h)
        omega
      rw [age_zero h] at hstep
      omega
    have hh : 2 * (∑ j ∈ U, age D j) ≤
        2 * age D i + (U.erase i).card * ((U.erase i).card + 1) := by
      rw [← add_sum_erase U (age D) hi, mul_add]
      exact Nat.add_le_add_left ht _
    have heq : U.card * (U.card + 1) =
        2 * U.card + (U.erase i).card * ((U.erase i).card + 1) := by
      rw [← he]
      ring
    exact ⟨fun j hj => (hmax j hj).trans hle, by omega, fun _ _ => ⟨i, hi, by omega⟩⟩

def count (D : Finset (ZMod n)) := 2 * (∑ i, age D i)

theorem count_bound (hd : d < n) (hc : D.card ≤ d) :
    count D ≤ d * (d+1) ∧
      (0 < d → d * (d+1) ≤ count D → ∃ i ∈ D, age D i = d) := by
  obtain ⟨_, ht, he⟩ := run_count (proper hd hc) (Subset.rfl : D ⊆ D) (fun _ _ h => h)
  have hsum : count D = 2 * (∑ i ∈ D, age D i) := by
    rw [count, sum_subset (subset_univ D) (fun _ _ hi => age_zero (D := D) hi)]
  rw [hsum]
  refine ⟨ht.trans (Nat.mul_le_mul hc (by omega)), ?_⟩
  intro hp h
  have heq : D.card = d := by nlinarith
  rw [← heq] at hp h ⊢
  exact he (card_pos.mp hp) h

def grid (n : ℕ) (_i : ZMod n) : ℝ := 1 / n

theorem npos (n : ℕ) [NeZero n] : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)

theorem grid_mesh (n : ℕ) [NeZero n] : Mesh (grid n) := by
  refine ⟨fun _ => by unfold grid; positivity, ?_⟩
  simp [grid, ZMod.card, nsmul_eq_mul, (npos n).ne']

def best (n d : ℕ) : ℝ := (n + (d:ℝ)*(d+1)) / (n:ℝ)^2

theorem grid_loss (D : Finset (ZMod n)) :
    loss (grid n) D = ((n:ℝ) + count D) / (n:ℝ)^2 := by
  have he (i : ZMod n) : past (grid n) D i = (age D i : ℝ) * (1 / n) := by
    simp only [past, grid, sum_const, card_range, nsmul_eq_mul]
  unfold loss count
  simp only [he, grid, sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
  ring

theorem grid_upper (hd : d < n) : worst (grid n) d ≤ best n d := by
  refine worst_le fun D hc => ?_
  rw [grid_loss, best]
  refine div_le_div_of_nonneg_right (add_le_add_right ?_ _) (sq_nonneg _)
  exact_mod_cast (count_bound hd hc).1

end Robust
