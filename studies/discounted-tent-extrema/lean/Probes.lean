import Scales

/-! Isolated reflection probes read off a single coefficient weight. -/

noncomputable section
namespace Tent

def probe (p : ℝ) (n : ℕ) : ℝ := pull p (1-orbit p n) n

variable {p r l u : ℝ} {b : Weights}

theorem reflected (hp : UnitPt p) (n : ℕ) : UnitPt (1-orbit p n) := by
  obtain ⟨h,g⟩ := orbit_unit hp n
  constructor <;> linarith

theorem probe_props (hp : UnitPt p) (n : ℕ) :
    UnitPt (probe p n) ∧ |p-probe p n| = (1/2:ℝ)^n*clearance (orbit p n) := by
  obtain ⟨hu,_,hd,_⟩ := pull_props p (reflected hp n) n
  rw [(reflect_loss _).2.1] at hd
  exact ⟨hu,hd⟩

theorem probe_read (hb : Envelope b r l u) (hp : UnitPt p) (n : ℕ) :
    defect b p (probe p n) = b n * (2 * clearance (orbit p n)) := by
  obtain ⟨hx,ho,_,hz⟩ := pull_props p (reflected hp n) n
  have ht (j : ℕ) (hj : n < j) : orbit (probe p n) j = orbit p j := by
    induction j, hj using Nat.le_induction with
    | base =>
      change fold (orbit (pull p (1-orbit p n) n) n) = fold (orbit p n)
      rw [ho,(reflect_loss _).1]
    | succ _ _ ih => exact congrArg fold ih
  unfold probe at ht ⊢
  rw [(calibration hb hp hx).2,tsum_eq_single n,ho,(reflect_loss _).2.2]
  intro i hi
  rcases lt_or_gt_of_ne hi with hl|hl
  · rw [hz i hl,mul_zero]
  rw [ht i hl]
  simp [loss]

theorem near_fold (hg : Regular p) (ha : ¬Separated p) (N : ℕ) :
    ∃ i m : ℕ, N ≤ m ∧ (1/2:ℝ)^m/8 < clearance (orbit p i) ∧
      clearance (orbit p i) ≤ (1/2:ℝ)^m/4 := by
  unfold Separated at ha
  push Not at ha
  obtain ⟨i,hi⟩ := ha (N+2)
  have hb : 4 * clearance (orbit p i) < (1/2:ℝ)^N := by
    rw [pow_add] at hi
    linarith
  have hN := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := N)
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near_of_lt_one
    (mul_pos (by norm_num : (0:ℝ)<4) (hg i)) (hb.le.trans hN)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨i,m,?_,?_,by linarith⟩
  · by_contra! he
    have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (show m+1 ≤ N from he)
    linarith
  rw [pow_succ] at hm
  linarith

theorem probe_shell (hp : UnitPt p) {i m : ℕ}
    (hl : (1/2:ℝ)^m/8 < clearance (orbit p i)) (hu : clearance (orbit p i) ≤ (1/2:ℝ)^m/4) :
    Shell p (probe p i) (i+m) := by
  rw [Shell,(probe_props hp i).2,pow_add]
  have h := pow_pos (by norm_num : (0:ℝ)<1/2) i
  constructor
  · linarith only [mul_lt_mul_of_pos_left hl h]
  linarith only [mul_le_mul_of_nonneg_left hu h.le]

theorem lower_forces (hb : Envelope b r l u) (hp : UnitPt p) (hg : Regular p)
    (hr : 1/2 < r) (hl : Lower b r p) : Separated p := by
  obtain ⟨c,hc,h⟩ := hl
  have h₀ := hb.1.1
  have hu := hb.2.2.1
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (div_pos hc hu)
    (show (1/2:ℝ)/r < 1 from (div_lt_one h₀).mpr hr)
  by_contra ha
  obtain ⟨i,m,hm,ha',hb'⟩ := near_fold hg ha N
  have hv := h _ _ (probe_props hp i).1 (probe_shell hp ha' hb')
  rw [probe_read hb hp,pow_add] at hv
  have ht := (pow_le_pow_of_le_one (by positivity : 0 ≤ (1/2:ℝ)/r)
    ((div_lt_one h₀).mpr hr).le hm).trans_lt hN
  rw [div_pow,div_lt_div_iff₀ (pow_pos h₀ m) hu] at ht
  have hf := mul_le_mul (hb.2.2.2 i).2
    (show 2*clearance (orbit p i) ≤ (1/2:ℝ)^m by linarith [hg i])
    (by linarith [hg i]) (by positivity)
  linarith only [hv,hf,mul_lt_mul_of_pos_left ht (pow_pos h₀ i)]

theorem upper_forces (hb : Envelope b r l u) (hp : UnitPt p) (hg : Regular p)
    (hr : r < 1/2) (hu : Upper b r p) : Separated p := by
  obtain ⟨c,hc,h⟩ := hu
  have h₀ := hb.1.1
  have hl := hb.2.1
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (div_pos hl (by positivity : 0 < 4*c))
    (show r/(1/2:ℝ) < 1 from (div_lt_one (by norm_num)).mpr hr)
  by_contra ha
  obtain ⟨i,m,hm,ha',hb'⟩ := near_fold hg ha N
  have hv := h _ _ (probe_props hp i).1 (probe_shell hp ha' hb')
  rw [probe_read hb hp,pow_add] at hv
  have ht := (pow_le_pow_of_le_one (by positivity : 0 ≤ r/(1/2:ℝ))
    ((div_lt_one (by norm_num : (0:ℝ)<1/2)).mpr hr).le hm).trans_lt hN
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity)] at ht
  have hf := mul_le_mul (hb.2.2.2 i).1
    (show (1/2:ℝ)^m/4 ≤ 2*clearance (orbit p i) by linarith)
    (by positivity) (weight_pos hb i).le
  linarith only [hv,hf,mul_lt_mul_of_pos_left ht (pow_pos h₀ i)]

end Tent
