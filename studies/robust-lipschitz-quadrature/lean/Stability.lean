import Windows

/-!
# A finite remainder formula

The centered gap vector separates a linear term from a positive semidefinite
quadratic term. Averaging that exact identity gives a global stability bound.
-/
open Finset
noncomputable section
namespace Robust
variable {n : ℕ} [NeZero n] {g : Data n} {d : ℕ}

def energy (x : Data n) := ∑ i, x i ^ 2

def dev (g : Data n) (i : ZMod n) := g i - 1/n

def residual (x : Data n) (i : ZMod n) (d : ℕ) :=
  energy x - window (fun j => x j ^ 2) i (d+1) + window x i (d+1)^2

theorem dev_zero (hg : Mesh g) : ∑ i, dev g i = 0 := by
  change ∑ i, (g i - grid n i) = 0
  rw [sum_sub_distrib, hg.2, (grid_mesh n).2, sub_self]

omit [NeZero n] in
theorem window_dev (g : Data n) (i : ZMod n) (l : ℕ) :
    window (dev g) i l = window g i l - l*(1/(n:ℝ)) := by
  simp [window, dev, sum_sub_distrib, sum_const, nsmul_eq_mul]

theorem energy_dev (hg : Mesh g) :
    energy (dev g) = energy g - 2 * (1/n) * 1 + n * (1/(n:ℝ))^2 := by
  unfold energy dev
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul, hg.2]
  ring

omit [NeZero n] in
theorem window_sq_dev (g : Data n) (i : ZMod n) (l : ℕ) :
    window (fun j => dev g j ^ 2) i l =
      window (fun j => g j ^ 2) i l - 2*(1/n)*window g i l + l*(1/(n:ℝ))^2 := by
  unfold window dev
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul]
  ring

theorem burst_center (hg : Mesh g) (i : ZMod n) (d : ℕ) :
    burst g i d = best n d + 2*d*(1/(n:ℝ))*window (dev g) i (d+1) +
      residual (dev g) i d := by
  have hn := npos n
  rw [residual, energy_dev hg, window_sq_dev, window_dev, Nat.cast_add, Nat.cast_one,
    burst, best, energy]
  field_simp
  ring

theorem window_sq_le (hd : d < n) (x : Data n) (i : ZMod n) :
    window (fun j => x j ^ 2) i (d+1) ≤ energy x := by
  let F (k : ℕ) := i + (k : ZMod n)
  have hinj : Set.InjOn F ↑(range (d+1)) := by
    intro a ha b hb hab
    have h := congrArg ZMod.val (add_left_cancel hab : (a : ZMod n) = b)
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h
  unfold window energy
  rw [← sum_image (f := fun j => x j ^ 2) hinj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem linear_cost (hg : Mesh g) (hd : d < n) (i : ZMod n) :
    2*d*(1/(n:ℝ))*window (dev g) i (d+1) ≤ worst g d - best n d := by
  have h := loss_le g (block_card i hd).le
  rw [burst_loss hd, burst_center hg, residual] at h
  linarith only [h, window_sq_le hd (dev g) i, sq_nonneg (window (dev g) i (d+1))]

theorem stability (hg : Mesh g) (hd : d < n) :
    ((n:ℝ)-d-1)*energy (dev g) + (∑ i, window (dev g) i (d+1)^2) ≤
      n * (worst g d - best n d) := by
  have h (i : ZMod n) : 2*d*(1/(n:ℝ))*window (dev g) i (d+1) +
      residual (dev g) i d ≤ worst g d - best n d := by
    have h₁ := loss_le g (block_card i hd).le
    rw [burst_loss hd, burst_center hg] at h₁
    linarith only [h₁]
  have ht := sum_le_sum (s := univ) (fun i _ => h i)
  simp only [residual, sum_add_distrib, sum_sub_distrib, ← mul_sum, total_window,
    dev_zero hg, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, energy] at ht
  unfold energy
  linarith only [ht]

theorem best_le (hg : Mesh g) (hd : d < n) : best n d ≤ worst g d := by
  have hn : (d:ℝ)+1 ≤ n := by exact_mod_cast hd
  have h := stability hg hd
  have he : 0 ≤ energy (dev g) := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ (npos n)
  linarith only [h, mul_nonneg (show 0 ≤ (n:ℝ)-d-1 by linarith) he,
    sum_nonneg (s := univ) (fun i _ => sq_nonneg (window (dev g) i (d+1)))]

theorem grid_exact (hd : d < n) : worst (grid n) d = best n d :=
  le_antisymm (grid_upper hd) (best_le (grid_mesh n) hd)

theorem unique_grid (hg : Mesh g) (hd : d+1 < n) :
    worst g d = best n d ↔ g = grid n := by
  constructor
  · intro he
    have hs := stability hg (show d < n by omega)
    rw [he, sub_self, mul_zero] at hs
    have hn : (0:ℝ) < (n:ℝ)-d-1 := by
      have hl : (d:ℝ)+1 < n := by exact_mod_cast hd
      linarith
    funext i
    have h₁ : (dev g i)^2 ≤ energy (dev g) :=
      single_le_sum (f := fun j => dev g j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have he' := nonpos_of_mul_nonpos_right (show ((n:ℝ)-d-1)*energy (dev g) ≤ 0 by
      linarith only [hs, sum_nonneg (s := univ)
        (fun j _ => sq_nonneg (window (dev g) j (d+1)))]) hn
    exact sub_eq_zero.mp (show dev g i = 0 by nlinarith)
  · rintro rfl
    exact grid_exact (by omega)

end Robust
