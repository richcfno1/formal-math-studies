import KBoundsUnit

namespace Peak
noncomputable section
namespace KB
variable {x y : ℝ}

theorem steps (m : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)*F (m+1) x y ≤ F (m+2) x y ∧
    F (m+2) x y ≤ (x+y+|x-y|)*F (m+1) x y := by
  have hu : |x-y| ≤ x+y := abs_le.mpr ⟨by linarith,by linarith⟩
  have he := pow_le_pow_left₀ (abs_nonneg _) hu m
  have h₁ := mul_nonneg (sub_nonneg.mpr hu) (pow_nonneg (abs_nonneg (x-y)) (m+1))
  have h₂ := mul_nonneg (mul_nonneg (abs_nonneg (x-y)) (add_nonneg hx hy)) (sub_nonneg.mpr he)
  unfold F
  simp only [pow_succ] at h₁ ⊢
  constructor <;> linarith

theorem S_bound (m : ℕ) (hx : 0 ≤ x) (xy : x ≤ y) :
    2*y^m ≤ S m x y := by
  have hy := hx.trans xy
  induction m with
  | zero => norm_num [S]
  | succ m ih =>
    rw [Sleft m xy,pow_succ]
    linarith [mul_le_mul_of_nonneg_left ih hy,mul_nonneg hx (Fnn m hx hy)]

theorem F_bound (m : ℕ) (hx : 0 ≤ x) (xy : x ≤ y) :
    2*x*((m:ℝ)+1)*y^m ≤ F (m+1) x y := by
  have hy := hx.trans xy
  induction m with
  | zero =>
    simp only [F,abs_of_nonpos (sub_nonpos.mpr xy),Nat.zero_add,pow_one,Nat.cast_zero,pow_zero]
    linarith
  | succ m ih =>
    rw [Fleft _ xy,Nat.cast_succ,pow_succ y]
    have h := mul_le_mul_of_nonneg_left (S_bound (m+1) hx xy) hx
    rw [pow_succ y] at h
    linarith [mul_le_mul_of_nonneg_left ih hy]

theorem sharper (m : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (xy : x ≤ y) :
    F (m+4) x y ≤ (1+x+(1-x)^3 / ((m:ℝ)+3)) * F (m+3) x y := by
  obtain ⟨xp,x1⟩ := hx
  obtain ⟨yp,y1⟩ := hy
  have h : 0 ≤ 1-x := by linarith
  have p : y-x ≤ y*(1-x) := by nlinarith
  have b₁ := pow_le_pow_left₀ (sub_nonneg.mpr xy) p 3
  have b₂ := pow_le_pow_left₀ (sub_nonneg.mpr xy) (show y-x ≤ y by linarith) m
  have r : (y-x)^(m+3) ≤ y^(m+2)*(1-x)^3 := by
    rw [pow_add,pow_add]
    refine (mul_le_mul b₂ b₁ (by positivity) (by positivity)).trans ?_
    rw [mul_pow]
    calc
      _ = y^m * y^3 * (1-x)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (show y^3 ≤ y^2 by nlinarith [mul_le_mul_of_nonneg_left y1 (sq_nonneg y)])
          (by positivity)) (by positivity)
  have lower := F_bound (m+2) xp xy
  push_cast at lower
  have fr : 2*x*(y-x)^(m+3) ≤ (1-x)^3 / ((m:ℝ)+3) * F (m+3) x y := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have a := mul_le_mul_of_nonneg_left lower (show 0 ≤ (1-x)^3 by positivity)
    have b := mul_le_mul_of_nonneg_left r (show 0 ≤ 2*x*((m:ℝ)+3) by positivity)
    linarith
  have eq : F (m+4) x y = (x+y)*F (m+3) x y + 2*x*(y-x)^(m+3) := by
    unfold F
    rw [abs_of_nonpos (sub_nonpos.mpr xy),neg_sub,pow_succ (x+y) (m+3),pow_succ (y-x) (m+3)]
    ring
  rw [eq,add_mul (1+x)]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Fnn _ xp yp)) fr

end KB
end
end Peak
