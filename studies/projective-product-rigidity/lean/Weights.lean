import Frames

/-! # Moment constraints, alignment and rounding -/
namespace Projective
open Finset
noncomputable section
variable {J : Type} [Fintype J] {z x y : J → ℝ}

def mass (z : J → ℝ) : ℝ := ∑ i, z i
def moment (z x : J → ℝ) : ℝ := ∑ i, z i * x i
def corr (z x y : J → ℝ) : ℝ := ∑ i, z i * x i * y i
def link (u v : J → ℝ) : J → ℝ := fun i => u i * v i

omit [Fintype J] in
theorem link_pos {u v : J → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (i : J) :
    0 < link u v i := mul_pos (hu i) (hv i)

theorem mass_pos [Nonempty J] (hz : ∀ i, 0 < z i) : 0 < mass z :=
  sum_pos (fun i _ => hz i) univ_nonempty

theorem unit_mul {u v : ℝ} (hu : UnitBox u) (hv : UnitBox v) : UnitBox (u*v) := by
  obtain ⟨h1,h2⟩ := hu
  obtain ⟨h3,h4⟩ := hv
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 1+u by linarith) (show 0 ≤ 1+v by linarith),
      mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h4)]
  · nlinarith [mul_nonneg (show 0 ≤ 1+u by linarith) (sub_nonneg.mpr h4),
      mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 1+v by linarith)]

theorem moment_box (hz : ∀ i, 0 < z i) (hx : ∀ i, UnitBox (x i)) :
    -mass z ≤ moment z x ∧ moment z x ≤ mass z := by
  unfold mass moment
  rw [← sum_neg_distrib]
  constructor
  · exact sum_le_sum fun i _ => by simpa using mul_le_mul_of_nonneg_left (hx i).1 (hz i).le
  · exact sum_le_sum fun i _ => by simpa using mul_le_mul_of_nonneg_left (hx i).2 (hz i).le

theorem difference_bound (hz : ∀ i, 0 < z i) (hx : ∀ i, UnitBox (x i))
    (hy : ∀ i, UnitBox (y i)) : moment z x - moment z y ≤ mass z - corr z x y := by
  unfold moment mass corr
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith [mul_nonneg (hz i).le (mul_nonneg (sub_nonneg.mpr (hx i).2)
    (show 0 ≤ 1+y i by linarith [(hy i).1]))]

theorem bonds [Nonempty J] (hz : ∀ i, 0 < z i) (hx : ∀ i, UnitBox (x i))
    (hy : ∀ i, UnitBox (y i)) : Bonds (mass z) (moment z x) (moment z y) (corr z x y) := by
  have hxy := moment_box hz (fun i => unit_mul (hx i) (hy i))
  have he : moment z (fun i => x i * y i) = corr z x y := by simp [moment,corr,mul_assoc]
  rw [he] at hxy
  have hyx : corr z x y = corr z y x := by simp [corr,mul_right_comm]
  exact ⟨mass_pos hz,(moment_box hz hx).1,(moment_box hz hx).2,
    (moment_box hz hy).1,(moment_box hz hy).2,hxy.1,hxy.2,difference_bound hz hx hy,
    by rw [hyx]; exact difference_bound hz hy hx⟩

theorem corr_eq (hz : ∀ i, 0 < z i) (hx : ∀ i, UnitBox (x i))
    (hy : ∀ i, UnitBox (y i)) : corr z x y = mass z ↔ Signs x ∧ x = y := by
  constructor
  · intro h
    have he (i : J) : x i * y i = 1 := by
      have hh : ∑ i, z i * (1 - x i*y i) = 0 := by
        simp only [mul_sub,mul_one,← mul_assoc,sum_sub_distrib]
        exact sub_eq_zero.mpr h.symm
      have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hz i).le
        (sub_nonneg.mpr (unit_mul (hx i) (hy i)).2))).mp hh i (mem_univ i)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hz i).ne')).symm
    have hxy : x = y := by
      funext i
      have hs {t : ℝ} (ht : UnitBox t) : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
      nlinarith [he i, hs (hx i), hs (hy i), sq_nonneg (x i-y i)]
    refine ⟨fun i => ?_,hxy⟩
    have hsq := he i
    rw [← hxy] at hsq
    exact sq_eq_one_iff.mp (by simpa [sq] using hsq)
  · rintro ⟨h,rfl⟩
    unfold corr mass
    exact sum_congr rfl fun i _ => by rw [mul_assoc,← sq,sign_sq h,mul_one]

theorem balanced_split [Nonempty J] (hz : ∀ i, 0 < z i) (hx : Signs x)
    (hm : moment z x = 0) : Split x := by
  refine ⟨hx,?_,?_⟩
  · by_contra! hh
    have e (i : J) : x i = -1 := (hx i).resolve_left (hh i)
    simp [moment,e] at hm
    exact (mass_pos hz).ne' hm
  · by_contra! hh
    have e (i : J) : x i = 1 := (hx i).resolve_right (hh i)
    simp [moment,e] at hm
    exact (mass_pos hz).ne' hm

/-- Choose the common endpoint nearest in total absolute distance. -/
def rounded (x y : J → ℝ) (i : J) : ℝ := if 0 ≤ x i+y i then 1 else -1

omit [Fintype J] in
theorem rounded_signs (x y : J → ℝ) : Signs (rounded x y) := by
  intro i
  unfold rounded
  split <;> simp

theorem rounding (hz : ∀ i, 0 < z i) (hx : ∀ i, UnitBox (x i))
    (hy : ∀ i, UnitBox (y i)) :
    ∑ i, z i * (|x i-rounded x y i| + |y i-rounded x y i|) ≤
      2 * (mass z - corr z x y) := by
  unfold mass corr
  rw [← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc, ← mul_one_sub, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hz i).le
  obtain ⟨h1,h2⟩ := hx i
  obtain ⟨h3,h4⟩ := hy i
  unfold rounded
  split
  · rw [abs_of_nonpos (sub_nonpos.mpr h2),abs_of_nonpos (sub_nonpos.mpr h4)]
    nlinarith [sq_nonneg (x i-y i)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg (sub_nonneg.mpr h3)]
    nlinarith [sq_nonneg (x i-y i)]

end
end Projective
