import KBasic

namespace Peak
noncomputable section

theorem K_two (x y : ℝ) : K 2 x y = min x y := by
  rcases le_total x y with h|h
  · norm_num [K,abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]
    ring
  · norm_num [K,abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]

theorem K_three (x y : ℝ) : K 3 x y = x*y := by
  norm_num [K,Nat.factorial, sq_abs]
  ring

namespace KB

def F (m : ℕ) (x y : ℝ) := (x+y)^m - |x-y|^m
def S (m : ℕ) (x y : ℝ) := (x+y)^m + |x-y|^m

variable {x y z : ℝ}

theorem Fnn (m : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ F m x y := by
  have h : |x-y| ≤ x+y := abs_le.mpr ⟨by linarith,by linarith⟩
  exact sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h m)

theorem Snn (m : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ S m x y := by
  unfold S
  positivity

theorem Fleft (m : ℕ) (h : x ≤ y) : F (m+1) x y = y*F m x y + x*S m x y := by
  unfold F S
  rw [abs_of_nonpos (sub_nonpos.mpr h),pow_succ,pow_succ]
  ring

theorem Sleft (m : ℕ) (h : x ≤ y) : S (m+1) x y = y*S m x y + x*F m x y := by
  unfold F S
  rw [abs_of_nonpos (sub_nonpos.mpr h),pow_succ,pow_succ]
  ring

theorem Fright (m : ℕ) (h : y ≤ x) : F (m+1) x y = x*F m x y + y*S m x y := by
  unfold F S
  rw [abs_of_nonneg (sub_nonneg.mpr h),pow_succ,pow_succ]
  ring

theorem Sright (m : ℕ) (h : y ≤ x) : S (m+1) x y = x*S m x y + y*F m x y := by
  unfold F S
  rw [abs_of_nonneg (sub_nonneg.mpr h),pow_succ,pow_succ]
  ring

theorem increasing (m : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (xz : x ≤ z) :
    F m x y ≤ F m z y ∧ S m x y ≤ S m z y := by
  induction m generalizing x z with
  | zero => simp [F,S]
  | succ m ih =>
    have left {u v : ℝ} (hu : 0 ≤ u) (uv : u ≤ v) (vy : v ≤ y) :
        F (m+1) u y ≤ F (m+1) v y ∧ S (m+1) u y ≤ S (m+1) v y := by
      rw [Fleft _ (uv.trans vy),Fleft _ vy,Sleft _ (uv.trans vy),Sleft _ vy]
      obtain ⟨p,q⟩ := ih hu uv
      exact ⟨add_le_add (mul_le_mul_of_nonneg_left p hy) (mul_le_mul uv q (Snn m hu hy) (hu.trans uv)),
        add_le_add (mul_le_mul_of_nonneg_left q hy) (mul_le_mul uv p (Fnn m hu hy) (hu.trans uv))⟩
    have right {u v : ℝ} (yu : y ≤ u) (uv : u ≤ v) :
        F (m+1) u y ≤ F (m+1) v y ∧ S (m+1) u y ≤ S (m+1) v y := by
      rw [Fright _ yu,Fright _ (yu.trans uv),Sright _ yu,Sright _ (yu.trans uv)]
      obtain ⟨p,q⟩ := ih (hy.trans yu) uv
      have hu := hy.trans yu
      exact ⟨add_le_add (mul_le_mul uv p (Fnn m hu hy) (hu.trans uv)) (mul_le_mul_of_nonneg_left q hy),
        add_le_add (mul_le_mul uv q (Snn m hu hy) (hu.trans uv)) (mul_le_mul_of_nonneg_left p hy)⟩
    rcases le_total z y with h|h
    · exact left hx xz h
    rcases le_total y x with g|g
    · exact right g xz
    obtain ⟨p,q⟩ := left hx g le_rfl
    obtain ⟨r,s⟩ := right le_rfl h
    exact ⟨p.trans r,q.trans s⟩

theorem scale (m : ℕ) (hx : 0 ≤ x) (y z : ℝ) :
    F m (x*y) (x*z) = x^m * F m z y := by
  unfold F
  rw [← mul_add,← mul_sub,abs_mul,abs_of_nonneg hx,mul_pow,mul_pow,abs_sub_comm y z,add_comm y z]
  ring

end KB

theorem K_mono (d : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    MonotoneOn (fun x => K d x y) (Set.Ici 0) := by
  intro x hx z _ xz
  exact div_le_div_of_nonneg_right (KB.increasing _ hx hy xz).1 (by positivity)

end
end Peak
