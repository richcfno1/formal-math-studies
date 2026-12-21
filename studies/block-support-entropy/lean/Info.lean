import BlockDefs

namespace BlockBound
open Finset

variable {Ω A B : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq A] [DecidableEq B]

omit [Nonempty Ω] in
theorem info_count_pos (f : Ω → A) (x : Ω) : 0 < (count f (f x) : ℝ) := by
  apply Nat.cast_pos.mpr
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

omit [Nonempty Ω] in
theorem info_count_sum (f : Ω → A) :
    (∑ a ∈ univ.image f, (count f a : ℝ)) = Fintype.card Ω := by
  have h := sum_fiberwise_of_maps_to (s := univ) (t := univ.image f) (g := f)
    (fun x hx => mem_image_of_mem f hx) (fun _ => (1 : ℝ))
  simpa [count] using h

theorem info_mono (f : Ω → A) (g : Ω → B) (le : ∀ x y, g x = g y → f x = f y) :
    info f ≤ info g := by
  unfold info mean
  apply div_le_div_of_nonneg_right _ (Nat.cast_pos.mpr Fintype.card_pos).le
  refine sum_le_sum fun x _ => sub_le_sub_left (Real.log_le_log (info_count_pos g x) ?_) _
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  obtain ⟨h, he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨h, le y x he⟩

theorem info_injective (f : Ω → A) (inj : Function.Injective f) :
    info f = Real.log (Fintype.card Ω) := by
  classical
  have h : ∀ x, count f (f x) = 1 := by
    intro x
    unfold count
    refine Eq.trans (congrArg Finset.card ?_) (card_singleton x)
    ext y
    simp [inj.eq_iff]
  simp only [info, mean, h, Nat.cast_one, Real.log_one, sub_zero, sum_const, card_univ,
    nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Compare the empirical entropy with any positive reference mass on the image. -/
theorem info_gibbs (f : Ω → A) (p : A → ℝ) (z : ℝ) (hz : 0 < z)
    (pos : ∀ x, 0 < p (f x)) (norm : (∑ a ∈ univ.image f, p a) ≤ z) :
    info f ≤ mean (fun x => Real.log z - Real.log (p (f x))) := by
  have hn : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he : (∑ x, (Fintype.card Ω : ℝ) / z * p (f x) / count f (f x)) =
      (Fintype.card Ω : ℝ) / z * ∑ a ∈ univ.image f, p a := by
    rw [mul_sum]
    symm
    apply sum_image'
    intro x _
    have hx := info_count_pos f x
    calc
      _ = ∑ _ ∈ univ.filter (fun y => f y = f x),
            (Fintype.card Ω : ℝ) / z * p (f x) / count f (f x) := by
        rw [sum_const, nsmul_eq_mul, ← mul_div_assoc]
        exact (mul_div_cancel_left₀ _ hx.ne').symm
      _ = _ := by
        refine sum_congr rfl fun y hy => ?_
        rw [(mem_filter.mp hy).2]
  unfold info mean
  apply div_le_div_of_nonneg_right _ hn.le
  rw [← sub_nonpos, ← sum_sub_distrib]
  calc
    _ ≤ ∑ x, ((Fintype.card Ω : ℝ) / z * p (f x) / count f (f x) - 1) := by
      refine sum_le_sum fun x _ => ?_
      have hx := info_count_pos f x
      have hp := mul_pos (div_pos hn hz) (pos x)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hp hx)
      rw [Real.log_div hp.ne' hx.ne', Real.log_mul (div_pos hn hz).ne' (pos x).ne',
        Real.log_div hn.ne' hz.ne'] at hlog
      linarith only [hlog]
    _ ≤ 0 := by
      rw [sum_sub_distrib, he, sum_const, nsmul_eq_mul, card_univ, mul_one, sub_nonpos]
      exact (mul_le_mul_of_nonneg_left norm (div_pos hn hz).le).trans_eq
        (div_mul_cancel₀ _ hz.ne')

theorem info_card (f : Ω → A) : info f ≤ Real.log (univ.image f).card := by
  have hz : 0 < ((univ.image f).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (image_nonempty.mpr univ_nonempty))
  have h := info_gibbs f (fun _ => 1) _ hz (fun _ => one_pos) (by simp)
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [mean, Real.log_one, sub_zero, sum_const, card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hn] using h

theorem info_cross [Fintype A] (f : Ω → A) (p : A → ℝ) (pos : ∀ a, 0 < p a)
    (norm : (∑ a, p a) ≤ 2) :
    info f ≤ mean (fun x => - Real.log (p (f x))) + Real.log 2 := by
  have h := info_gibbs f p 2 zero_lt_two (fun x => pos (f x))
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => (pos a).le)).trans norm)
  unfold mean at *
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, sub_div,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at h
  rw [sum_neg_distrib, neg_div, add_comm, ← sub_eq_add_neg]
  exact h

theorem info_given {T : Type} [Fintype T] [Nonempty T] (f : Ω × T → A) :
    mean (fun t => info (fun x => f (x,t))) ≤ info f := by
  have h (t : T) : info (fun x => f (x,t)) ≤
      mean (fun x => Real.log (Fintype.card (Ω × T)) - Real.log (count f (f (x,t)))) := by
    apply info_gibbs (fun x => f (x,t)) (fun a => (count f a : ℝ)) _
      (Nat.cast_pos.mpr Fintype.card_pos) (fun x => info_count_pos f (x,t))
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)).trans_eq
      (info_count_sum f)
    intro a ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem f (mem_univ (x,t))
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun t _ => h t))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card T))) (le_of_eq ?_)
  unfold info mean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, sum_comm (s := (univ : Finset Ω))]
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv, mul_assoc]

end BlockBound
