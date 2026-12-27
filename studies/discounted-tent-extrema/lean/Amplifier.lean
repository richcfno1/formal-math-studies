import Noise

/-! Exact sensitivity of the maximizing orbit to weighted coefficient errors. -/

noncomputable section
namespace Tent

def gain (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => gain r n + ((1/2)/r)^(n+1)

def base (r : ℝ) (i : ℕ) : ℝ := r^i

variable {r p x d : ℝ} {a : Weights}

theorem base_envelope (hr : Discount r) : Envelope (base r) r 1 1 :=
  ⟨hr,one_pos,one_pos,fun _ => by simp [base]⟩

theorem exact_defect (hr : Discount r) (hp : UnitPt p) (hx : UnitPt x) :
    defect (base r) p x = energy r p x := (calibration (base_envelope hr) hp hx).2

theorem gain_step (r : ℝ) (n : ℕ) : gain r (n+1) = 1 + ((1/2)/r)*gain r n := by
  induction n with
  | zero => simp [gain]
  | succ n ih =>
    rw [gain,pow_succ _ (n+1)]
    conv_rhs => rw [gain]
    linarith

theorem probe_drift (hr : Discount r) (hp : UnitPt p) (n : ℕ) :
    drift r p (probe p n) = r^n * clearance (orbit p n) * gain r n := by
  induction n generalizing p with
  | zero =>
    rw [drift_step hr hp (probe_props hp _).1,(probe_props hp 0).2]
    have he : fold (probe p 0) = fold p := (reflect_loss p).1
    rw [he,drift]
    simp [gain]
  | succ n ih =>
    have he : fold (probe p (n+1)) = probe (fold p) n := by
      rw [probe,pull,advance]
      exact (back_props p (probe_props (fold_unit hp) n).1).2.1
    rw [drift_step hr hp (probe_props hp _).1,he,ih (fold_unit hp),
      (probe_props hp (n+1)).2,advance,gain]
    have h : r^(n+1) * ((1/2)/r)^(n+1) = (1/2:ℝ)^(n+1) := by
      rw [← mul_pow,mul_div_cancel₀ _ hr.1.ne']
    rw [mul_add,mul_right_comm _ (clearance _) (((1/2)/r)^(n+1)),h]
    ring

theorem gain_forces (hr : Discount r) (hd : 0 < d)
    (h : ∀ n, d*gain r n ≤ 2) : d*r ≤ 2*r - 1 := by
  let S := Set.range (gain r)
  have hb : BddAbove S := by
    refine ⟨2/d,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (le_div_iff₀ hd).mpr (by rw [mul_comm]; exact h _)
  have hu (n : ℕ) : gain r n ≤ sSup S := le_csSup hb ⟨n,rfl⟩
  have hm : sSup S ≤ 2*r*(sSup S-1) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    have he := hu (n+1)
    rw [gain_step] at he
    have hh := mul_le_mul_of_nonneg_left he hr.1.le
    have hv : r * ((1/2)/r * gain r n) = gain r n / 2 := by
      have := hr.1
      field_simp
    linarith only [hh,hv]
  have h₁ : 1 ≤ sSup S := hu 0
  have h₂ : 0 < 2*r-1 := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ sSup S-1 by linarith)]
  have he : sSup S ≤ 2/d := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    exact (le_div_iff₀ hd).mpr (by rw [mul_comm]; exact h _)
  have hs := (le_div_iff₀ hd).mp he
  linarith only [mul_le_mul_of_nonneg_left hm hd.le,
    mul_le_mul_of_nonneg_left hs h₂.le]

theorem stable_forces (hr : Discount r) (hp : UnitPt p) (hg : Regular p)
    (hd : 0 < d) (hs : Stable (base r) r p d) : d*r ≤ 2*r-1 := by
  apply gain_forces hr hd
  intro n
  have ht := (box_duality hr hd.le hp).mp hs _ (probe_props hp n).1
  rw [probe_read (base_envelope hr) hp,probe_drift hr hp,base] at ht
  exact le_of_mul_le_mul_left (by linarith only [ht])
    (mul_pos (pow_pos hr.1 n) (hg n))

theorem sharp_margin (hr : Discount r) (hp : UnitPt p) (hx : UnitPt x)
    (ha : Box r d a) (hm : d*r ≤ 2*r-1) :
    |p-x| ≤ r * (score (base r) p p + tilt a p - (score (base r) p x + tilt a x)) := by
  have hh : 0 ≤ drift r p x :=
    tsum_nonneg fun i => mul_nonneg (pow_nonneg hr.1.le i) (abs_nonneg _)
  have he := balance hr hp hx
  rw [← exact_defect hr hp hx,defect] at he
  linarith only [he,mul_le_mul_of_nonneg_right hm hh,
    mul_le_mul_of_nonneg_left (tilt_cost hr ha hp hx) hr.1.le]

end Tent
