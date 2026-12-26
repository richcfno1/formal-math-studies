import Resonance

/-!
# Explicit inversion for coprime windows

A run of u windows, spaced by their length l, covers whole turns and one
extra edge when ul = 1 modulo n. The following proof uses a first difference
and the zero mean, so no division by l is needed.
-/
open Finset
noncomputable section
namespace Robust
variable {n : ℕ} [NeZero n] {l u : ℕ} {x : Data n}

def Undo (n l u : ℕ) : Prop := u < n ∧ (u : ZMod n)*l = 1

def stride (x : Data n) (l u : ℕ) (i : ZMod n) :=
  ∑ j ∈ range u, x (i + (j : ZMod n) * l)

theorem inverse_exists (h : l.Coprime n) : ∃ u, Undo n l u := by
  let a := ((ZMod.unitOfCoprime l h)⁻¹ : (ZMod n)ˣ)
  refine ⟨(a : ZMod n).val, ZMod.val_lt _, ?_⟩
  rw [ZMod.natCast_zmod_val]
  exact (ZMod.unitOfCoprime l h).inv_val

theorem stride_sum (x : Data n) (l u : ℕ) : ∑ i, stride x l u i = u * ∑ i, x i := by
  unfold stride
  rw [sum_comm]
  simp only [sum_shift, sum_const, card_range, nsmul_eq_mul]

omit [NeZero n] in
theorem stride_step (hu : Undo n l u) (x : Data n) (i : ZMod n) :
    stride x l u (i+l) - stride x l u i = x (i+1) - x i := by
  have he := sum_range_succ (fun j : ℕ => x (i+(j : ZMod n)*l)) u
  rw [sum_range_succ'] at he
  have h (j : ℕ) : i + ((j+1 : ℕ) : ZMod n)*l = i + l + (j : ZMod n)*l := by
    rw [Nat.cast_succ]
    ring
  simp only [h, Nat.cast_zero, zero_mul, add_zero, hu.2] at he
  unfold stride
  linarith only [he]

theorem window_stride (hu : Undo n l u) (hx : ∑ j, x j = 0) (i : ZMod n) :
    window (stride x l u) i l = x i := by
  let v (j : ZMod n) := window (stride x l u) j l - x j
  have h (j : ZMod n) : v (j+1) = v j := by
    unfold v
    linarith only [window_slide (stride x l u) j l, stride_step hu x j]
  have hs : ∑ j, v j = 0 := by
    unfold v
    rw [sum_sub_distrib, total_window, stride_sum, hx]
    ring
  have ht : ∑ j, v j = n * v i := by
    simp only [shift_const h, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (ht.symm.trans hs)).resolve_left (npos n).ne')

theorem stride_window (hu : Undo n l u) (hx : ∑ j, x j = 0) (i : ZMod n) :
    stride (fun j => window x j l) l u i = x i := by
  refine Eq.trans ?_ (window_stride hu hx i)
  unfold stride window
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [add_right_comm]

omit [NeZero n] in
theorem stride_inj (hu : Undo n l u) (i : ZMod n) :
    Set.InjOn (fun k : ℕ => i+(k:ZMod n)*l) ↑(range u) := by
  intro a ha b hb he
  have h := congrArg (fun z : ZMod n => (u : ZMod n)*z) (add_left_cancel he)
  change (u : ZMod n) * (a*l) = u * (b*l) at h
  rw [mul_left_comm, mul_left_comm (u : ZMod n) b, hu.2, mul_one, mul_one] at h
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ((mem_range.mp ha).trans hu.1),
    ZMod.val_natCast_of_lt ((mem_range.mp hb).trans hu.1)] at hv

theorem stride_bounds (hu : Undo n l u) (hx : ∑ j, x j = 0)
    {C : ℝ} (hC : ∀ i, x i ≤ C) (i : ZMod n) :
    -((n:ℝ)-u)*C ≤ stride x l u i ∧ stride x l u i ≤ u*C := by
  let U := (range u).image (fun k : ℕ => i+(k:ZMod n)*l)
  have hc : U.card = u := by rw [show U = _ from rfl, card_image_of_injOn (stride_inj hu i), card_range]
  have h (T : Finset (ZMod n)) : (∑ j ∈ T, x j) ≤ T.card*C := by
    exact (sum_le_sum (s := T) (fun j _ => hC j)).trans_eq (by rw [sum_const, nsmul_eq_mul])
  have he : ∑ j ∈ U, x j = stride x l u i := sum_image (stride_inj hu i)
  rw [← he]
  have hs := h (univ \ U)
  rw [card_sdiff_of_subset (subset_univ _), hc, card_univ, ZMod.card,
    Nat.cast_sub hu.1.le] at hs
  have ht := sum_sdiff (subset_univ U) (f := x)
  rw [hx] at ht
  exact ⟨by linarith only [ht, hs], by rw [← hc]; exact h U⟩

theorem sharp_sided {g : Data n} {d : ℕ} (hg : Mesh g) (hd : d < n)
    (hu : Undo n (d+1) u) (i : ZMod n) :
    let C := worst g d - best n d
    let P := 2*d*(1/(n:ℝ))
    (-((n:ℝ)-u)*C ≤ P*dev g i ∧ P*dev g i ≤ u*C) := by
  have hs : ∑ j, slope (dev g) d j = 0 := by
    simp only [slope, ← mul_sum, total_window, dev_zero hg, mul_zero]
  have h := stride_bounds hu hs (linear_cost hg hd) i
  have he : stride (slope (dev g) d) (d+1) u i = 2*d*(1/(n:ℝ))*dev g i := by
    unfold slope stride
    rw [← mul_sum]
    exact congrArg (fun y => 2*d*(1/(n:ℝ))*y) (stride_window hu (dev_zero hg) i)
  rw [he] at h
  exact h

end Robust
