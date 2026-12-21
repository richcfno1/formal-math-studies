import BitDefs
import Info

namespace BlockBound

open Finset

/-- The identity remains valid if the count of one outcome is zero. -/
theorem bit_log_term (a n : ℝ) (hn : 0 < n) :
    n * (a / n * Real.log (a / n)⁻¹) = a * (Real.log n - Real.log a) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [← mul_assoc, mul_div_cancel₀ _ hn.ne', Real.log_inv, Real.log_div ha hn.ne', neg_sub]

theorem bit_log_split (a b n : ℝ) (hn : 0 < n) (hs : a + b = n) :
    a * (Real.log n - Real.log a) + b * (Real.log n - Real.log b) =
      n * Real.binEntropy (a / n) := by
  have hb : 1 - a / n = b / n := by
    have he : b = n - a := by linarith only [hs]
    rw [he, sub_div, div_self hn.ne']
  rw [Real.binEntropy, hb, mul_add, bit_log_term _ _ hn, bit_log_term _ _ hn]

variable {Ω A : Type} [Fintype Ω] [DecidableEq A] (f : Ω → A) (b : Ω → Bool)

/-- Separate the two outcomes within a single fiber of the previous observation. -/
theorem bit_fiber_sum (a : A) (g : Bool → ℝ) :
    (∑ x ∈ univ.filter (fun x => f x = a), g (b x)) =
      (count (fun y => (f y, b y)) (a, true) : ℝ) * g true +
      (count (fun y => (f y, b y)) (a, false) : ℝ) * g false := by
  rw [← sum_fiberwise _ b (fun x => g (b x)), Fintype.sum_bool]
  have hs (v : Bool) :
      (∑ x ∈ (univ.filter (fun x => f x = a)).filter (fun x => b x = v), g (b x)) =
        (count (fun y => (f y, b y)) (a, v) : ℝ) * g v := by
    calc
      _ = ∑ _ ∈ (univ.filter (fun x => f x = a)).filter (fun x => b x = v), g v := by
        refine sum_congr rfl fun x hx => ?_
        rw [(mem_filter.mp hx).2]
      _ = _ := by simp only [count, Prod.mk.injEq, filter_filter, sum_const, nsmul_eq_mul]
  rw [hs, hs]

theorem bit_count_sum (a : A) :
    (count (fun y => (f y, b y)) (a, true) : ℝ) +
      count (fun y => (f y, b y)) (a, false) = count f a := by
  simpa only [count, mul_one, sum_const, nsmul_eq_mul] using
    (bit_fiber_sum f b a (fun _ => 1)).symm

theorem rate_bounds (x : Ω) : rate f b x ∈ Set.Icc (0 : ℝ) 1 := by
  have h := info_count_pos f x
  unfold rate
  refine ⟨div_nonneg (Nat.cast_nonneg _) h.le, (div_le_one h).mpr ?_⟩
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans_eq (bit_count_sum f b (f x))

/-- To compare two means it suffices to compare the sums on every occupied fiber. -/
theorem bit_mean_fibers (g h : Ω → ℝ)
    (he : ∀ x, (∑ y ∈ univ.filter (fun y => f y = f x), g y) =
      ∑ y ∈ univ.filter (fun y => f y = f x), h y) :
    mean g = mean h := by
  unfold mean
  have hm : ∀ x ∈ (univ : Finset Ω), f x ∈ univ.image f := fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm g, ← sum_fiberwise_of_maps_to hm h]
  congr 1
  apply sum_congr rfl
  intro a ha
  obtain ⟨x, _, rfl⟩ := mem_image.mp ha
  exact he x

theorem rate_fiber_const (x : Ω) (g : ℝ → ℝ) :
    (∑ y ∈ univ.filter (fun y => f y = f x), g (rate f b y)) =
      (count f (f x) : ℝ) * g (rate f b x) := by
  calc
    _ = ∑ _ ∈ univ.filter (fun y => f y = f x), g (rate f b x) := by
      refine sum_congr rfl fun y hy => ?_
      unfold rate
      rw [(mem_filter.mp hy).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl

theorem rate_mean :
    mean (rate f b) = mean (fun x => if b x = true then (1 : ℝ) else 0) := by
  apply bit_mean_fibers f
  intro x
  have lhs := rate_fiber_const f b x id
  have rhs := bit_fiber_sum f b (f x) (fun v => if v = true then 1 else 0)
  simp only [id_eq] at lhs
  rw [lhs, rhs]
  simp [rate, mul_div_cancel₀ _ (info_count_pos f x).ne']

theorem rate_entropy :
    info (fun x => (f x, b x)) - info f = mean (fun x => Real.binEntropy (rate f b x)) := by
  unfold info
  rw [← mean_minus]
  apply bit_mean_fibers f
  intro x
  let g : Bool → ℝ := fun v =>
    Real.log (count f (f x)) - Real.log (count (fun y => (f y, b y)) (f x, v))
  rw [rate_fiber_const]
  refine Eq.trans (b := ∑ y ∈ univ.filter (fun y => f y = f x), g (b y)) ?_ ?_
  · apply sum_congr rfl
    intro y hy
    dsimp only
    rw [(mem_filter.mp hy).2]
    unfold g
    ring
  · rw [bit_fiber_sum]
    exact bit_log_split _ _ _ (info_count_pos f x) (bit_count_sum f b (f x))

end BlockBound
