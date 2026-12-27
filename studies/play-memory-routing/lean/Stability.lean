import Cost

noncomputable section
namespace Memory
variable {ι : Type*}

theorem split_trip (x a : ℝ) (u v : List ℝ) :
    travel x (u ++ a :: v) = travel x (u ++ [a]) + travel a v := by
  induction u generalizing x with
  | nil => simp [travel_cons,travel_nil]
  | cons b _ ih =>
    rw [List.cons_append,List.cons_append,travel_cons,travel_cons,ih,add_assoc]

theorem endpoint (x a : ℝ) (u : List ℝ) : |a-x| ≤ travel x (u ++ [a]) := by
  simpa only [travel_nil,add_zero] using direct x a u []

theorem short_detour (x y z : ℝ) :
    ∃ t, ((x ≤ t ∧ t ≤ z) ∨ (z ≤ t ∧ t ≤ x)) ∧
      2*|y-t| + |z-x| = |y-x| + |z-y| := by
  rcases le_total x z with h|h
  · rcases le_total y x with l|l
    · exact ⟨x,.inl ⟨le_rfl,h⟩,by
        rw [abs_of_nonpos (sub_nonpos.mpr l),abs_of_nonneg (sub_nonneg.mpr h),
          abs_of_nonneg (sub_nonneg.mpr (l.trans h))]
        ring⟩
    rcases le_total z y with r|r
    · refine ⟨z,.inl ⟨h,le_rfl⟩,?_⟩
      simp only [abs_of_nonneg (sub_nonneg.mpr r),abs_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonpos (sub_nonpos.mpr r)]
      ring
    refine ⟨y,.inl ⟨l,r⟩,?_⟩
    rw [sub_self,abs_zero,abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonneg (sub_nonneg.mpr r)]
    ring
  · rcases le_total x y with l|l
    · refine ⟨x,.inr ⟨h,le_rfl⟩,?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr l),abs_of_nonpos (sub_nonpos.mpr h),
        abs_of_nonpos (sub_nonpos.mpr (h.trans l))]
      ring
    rcases le_total y z with r|r
    · refine ⟨z,.inr ⟨le_rfl,h⟩,?_⟩
      simp only [abs_of_nonpos (sub_nonpos.mpr r),abs_of_nonpos (sub_nonpos.mpr h),
        abs_of_nonpos (sub_nonpos.mpr l),abs_of_nonneg (sub_nonneg.mpr r)]
      ring
    refine ⟨y,.inr ⟨r,l⟩,?_⟩
    rw [sub_self,abs_zero,abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr l),abs_of_nonpos (sub_nonpos.mpr r)]
    ring

namespace Bank
variable (R : Bank ι)

theorem order_bound {p q : ι → ℝ} {x y d : ℝ} {i : ι}
    (hp : p i - q i ≤ d) (hx : x-y ≤ d) :
    R.step p x i - R.step q y i ≤ d := by
  rw [step,step, sub_le_iff_le_add,add_min,add_max]
  exact min_le_min (by linarith) (max_le_max (by linarith) (by linarith))

theorem nonexpansive {p q : ι → ℝ} {x y d : ℝ} {i : ι}
    (hp : |p i - q i| ≤ d) (hx : |x-y| ≤ d) :
    |R.step p x i - R.step q y i| ≤ d := by
  rw [abs_sub_le_iff] at hp hx ⊢
  exact ⟨R.order_bound hp.1 hx.1,R.order_bound hp.2 hx.2⟩

theorem detour {p : ι → ℝ} {x : ℝ} (hp : R.seated x p) (a : ℝ) (u : List ℝ) (i : ι) :
    2 * |R.step p a i - R.run p (u ++ [a]) i| + |a-x| ≤ travel x (u ++ [a]) := by
  induction u generalizing x p with
  | nil => simp [cons,nil,travel_cons,travel_nil]
  | cons b u ih =>
    obtain ⟨t,ht,he⟩ := short_detour x b a
    have hh := R.nonexpansive (p := p) (q := p) (i := i) (x := t) (y := b)
      (by rw [sub_self,abs_zero]; exact abs_nonneg _) (le_refl |t-b|)
    rw [abs_sub_comm t b] at hh
    have hr := R.nonexpansive (x := a) (y := a) hh (by simp)
    rw [R.interpolate hp ht] at hr
    rw [List.cons_append,R.cons,travel_cons]
    linarith only [he,hr,ih (R.seat p b),
      abs_sub_le (R.step p a i) (R.step (R.step p b) a i) (R.run (R.step p b) (u ++ [a]) i)]


end Bank
end Memory
