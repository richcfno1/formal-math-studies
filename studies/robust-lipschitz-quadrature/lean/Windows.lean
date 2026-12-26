import Counting

/-! A burst removes the next d readings and merges d+1 adjacent edges. -/
open Finset
noncomputable section
namespace Robust
variable {n : ℕ} [NeZero n] {d : ℕ} {D : Finset (ZMod n)} {i : ZMod n}

def window (g : Data n) (i : ZMod n) (l : ℕ) := ∑ j ∈ range l, g (i+j)

def block (i : ZMod n) (d : ℕ) : Finset (ZMod n) :=
  (range d).image fun j : ℕ => i + (j : ZMod n) + 1

def burst (g : Data n) (i : ZMod n) (d : ℕ) :=
  (∑ j, g j ^ 2) - window (fun j => g j ^ 2) i (d+1) + window g i (d+1) ^ 2

omit [NeZero n] in
theorem wstep (g : Data n) (i : ZMod n) (j : ℕ) :
    window g i (j+1) = window g i j + g (i+j) := sum_range_succ _ _

omit [NeZero n] in
theorem block_card (i : ZMod n) (hd : d < n) : (block i d).card = d := by
  unfold block
  rw [card_image_of_injOn, card_range]
  intro a ha b hb hab
  have h := congrArg ZMod.val (add_left_cancel (add_right_cancel hab) : (a : ZMod n) = b)
  rwa [ZMod.val_natCast_of_lt ((mem_range.mp ha).trans hd),
    ZMod.val_natCast_of_lt ((mem_range.mp hb).trans hd)] at h

omit [NeZero n] in
theorem before_block (i : ZMod n) (hd : d < n) : i ∉ block i d := by
  rintro hi
  obtain ⟨j, hj, he⟩ := mem_image.mp hi
  have h : ((j+1:ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_succ, ← add_right_inj i, ← add_assoc, he, add_zero]
  have hh := congrArg ZMod.val h
  have := mem_range.mp hj
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hh
  omega

theorem back_block (hd : d < n) (hc : D.card ≤ d) (ha : age D i = d) :
    D = block (i-(d:ZMod n)) d := by
  have hD := proper hd hc
  have key (l : ℕ) (a : ZMod n) (h : age D (a+l) = l) : block a l ⊆ D := by
    induction l with
    | zero => simp [block]
    | succ l ih =>
      have hi : a+(↑(l+1 : ℕ)) ∈ D := by
        by_contra he
        rw [age_zero he] at h
        omega
      rw [Nat.cast_succ, ← add_assoc] at h hi
      have ht := age_step hD hi
      rw [block, range_add_one, image_insert]
      exact insert_subset hi (ih (by omega))
  have hs := key d (i-(d:ZMod n)) (by rwa [sub_add_cancel])
  exact (eq_of_subset_of_card_le hs (by rw [block_card _ hd]; exact hc)).symm

theorem past_block (hd : d < n) (g : Data n) (i : ZMod n) {k : ℕ} (hk : k ≤ d) :
    past g (block i d) (i+k) = window g i k := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, past_zero g (before_block i hd), window, range_zero, sum_empty]
  | succ k ih =>
    have hD := proper hd (block_card i hd).le
    have he : i+(k : ZMod n)+1 ∈ block i d :=
      mem_image.mpr ⟨k, mem_range.mpr hk, rfl⟩
    rw [Nat.cast_succ, ← add_assoc, past_step g hD he, ih (by omega), wstep]

theorem burst_loss (hd : d < n) (g : Data n) (i : ZMod n) :
    loss g (block i d) = burst g i d := by
  let x (j : ZMod n) := 2 * g j * past g (block i d) j
  have hsub : (∑ j, x j) = ∑ j ∈ range (d+1), x (i+j) := by
    let F (k : ℕ) := i + (k : ZMod n)
    have hinj : Set.InjOn F ↑(range (d+1)) := by
      intro a ha b hb hab
      have h := congrArg ZMod.val (add_left_cancel hab : (a : ZMod n) = b)
      have ha' := mem_range.mp ha
      have hb' := mem_range.mp hb
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h
    rw [← sum_image hinj]
    symm
    refine sum_subset (subset_univ _) ?_
    intro j _ hj
    have hn : j ∉ block i d := by
      intro hmem
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hmem
      exact hj (mem_image.mpr ⟨k+1,mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hk)),
        by simp [F, add_assoc]⟩)
    simp [x, past_zero g hn]
  have hsum (l : ℕ) (hl : l ≤ d+1) :
      (∑ j ∈ range l, x (i+j)) = window g i l ^ 2 - window (fun j => g j ^ 2) i l := by
    induction l with
    | zero => simp [window]
    | succ l ih =>
      rw [sum_range_succ, ih (by omega), wstep, wstep]
      unfold x
      rw [past_block hd g i (by omega : l ≤ d)]
      ring
  rw [loss, sum_add_distrib, burst]
  rw [hsub, hsum _ le_rfl]
  ring

theorem total_window (g : Data n) (l : ℕ) :
    ∑ i, window g i l = l * ∑ i, g i := by
  unfold window
  rw [sum_comm]
  simp only [sum_shift, sum_const, card_range, nsmul_eq_mul]

end Robust
