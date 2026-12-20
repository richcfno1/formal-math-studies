import KBoundsCore
namespace Peak
noncomputable section
namespace KB

variable {x y z : ℝ}

theorem div_left (m : ℕ) (hx : 0 < x) (xz : x ≤ z) (zy : z ≤ y) :
    F m x y / x ≤ F m z y / z := by
  have hy : 0 ≤ y := (hx.le.trans xz).trans zy
  have hz := hx.trans_le xz
  induction m with
  | zero => simp [F]
  | succ m ih =>
    have identity {u : ℝ} (hu : 0 < u) (uy : u ≤ y) :
        F (m+1) u y / u = y*(F m u y / u) + S m u y := by
      rw [Fleft m uy]
      field_simp
    rw [identity hx (xz.trans zy),identity hz zy]
    exact add_le_add (mul_le_mul_of_nonneg_left ih hy) (increasing m hx.le hy xz).2

theorem div_right (m : ℕ) (hx : 0 < x) (hy : 0 ≤ y) (yx : y ≤ x) (xz : x ≤ z) :
    F (m+2) x y / x ≤ F (m+2) z y / z ∧ S (m+2) x y / x ≤ S (m+2) z y / z := by
  have hz := hx.trans_le xz
  have yz := yx.trans xz
  induction m with
  | zero =>
    rw [div_le_div_iff₀ hx hz,div_le_div_iff₀ hx hz]
    simp only [F,S,Nat.zero_add,sq_abs]
    constructor
    · exact le_of_eq (by ring)
    · have h := mul_nonneg (sub_nonneg.mpr xz)
        (sub_nonneg.mpr (mul_le_mul yx yz hy hx.le))
      linarith
  | succ m ih =>
    have identF {u : ℝ} (hu : 0 < u) (h : y ≤ u) :
        F (m+1+2) u y / u = F (m+2) u y + y*(S (m+2) u y / u) := by
      rw [Fright (m+2) h]
      field_simp
    have identS {u : ℝ} (hu : 0 < u) (h : y ≤ u) :
        S (m+1+2) u y / u = S (m+2) u y + y*(F (m+2) u y / u) := by
      rw [Sright (m+2) h]
      field_simp
    rw [identF hx yx,identF hz yz,identS hx yx,identS hz yz]
    obtain ⟨p,q⟩ := increasing (m+2) hx.le hy xz
    exact ⟨add_le_add p (mul_le_mul_of_nonneg_left ih.2 hy),
      add_le_add q (mul_le_mul_of_nonneg_left ih.1 hy)⟩

theorem inc {m : ℕ} (hm : 2 ≤ m) (hx : 0 < x) (hy : 0 ≤ y) (xz : x ≤ z) :
    F m x y / x ≤ F m z y / z := by
  rcases le_total z y with p|p
  · exact div_left m hx xz p
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 2 n]
  rcases le_total y x with q|q
  · exact (div_right n hx hy q xz).1
  exact (div_left _ hx q le_rfl).trans (div_right n (hx.trans_le q) hy le_rfl p).1

theorem dec (m : ℕ) (hm : 2 ≤ m+1) (hx : 0 < x) (hy : 0 ≤ y) (xz : x ≤ z) :
    F (m+1) z y / z^m ≤ F (m+1) x y / x^m := by
  have hz := hx.trans_le xz
  rcases hy.eq_or_lt with e|py
  · subst y
    simp [F,abs_of_nonneg hx.le,abs_of_nonneg hz.le]
  have ih := inc hm (mul_pos hx py) (mul_nonneg hx.le hz.le) (mul_le_mul_of_nonneg_right xz py.le)
  rw [div_le_div_iff₀ (by positivity) (by positivity), scale _ hx.le,
    mul_comm x z,scale _ hz.le,pow_succ,pow_succ] at ih
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < x*z*y by positivity)
  linarith

end KB

theorem K_inc_x {d : ℕ} (hd : 3 ≤ d) {y : ℝ} (hy : 0 ≤ y) :
    MonotoneOn (fun x => K d x y / x) (Set.Ioi 0) := by
  intro x hx z _ xz
  simp only [K]
  rw [div_right_comm,div_right_comm _ _ z]
  exact div_le_div_of_nonneg_right (KB.inc (by omega) hx hy xz) (by positivity)

theorem K_dec_pow {d : ℕ} (hd : 3 ≤ d) {y : ℝ} (hy : 0 ≤ y) :
    AntitoneOn (fun x => K d x y / x^(d-2)) (Set.Ioi 0) := by
  intro x hx z _ xz
  have eq : d-1 = d-2+1 := by omega
  simp only [K,eq]
  rw [div_right_comm,div_right_comm _ _ (x^(d-2))]
  exact div_le_div_of_nonneg_right (KB.dec _ (by omega) hx hy xz) (by positivity)

end
end Peak
