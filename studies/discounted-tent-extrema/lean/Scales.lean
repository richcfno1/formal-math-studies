import Endpoint

/-! Passing from a uniform clearance along the orbit to both bounds. -/

noncomputable section
namespace Tent

def Lower (b : Weights) (r p : ℝ) : Prop :=
  ∃ c > 0, ∀ n x, UnitPt x → Shell p x n → c*r^n ≤ defect b p x

def Upper (b : Weights) (r p : ℝ) : Prop :=
  ∃ C > 0, ∀ n x, UnitPt x → Shell p x n → defect b p x ≤ C*r^n

def Avoid (p : ℝ) (k : ℕ) : Prop :=
  ∀ i, (1/2:ℝ)^k ≤ clearance (orbit p i)

variable {p x r q l u : ℝ} {b : Weights} {k : ℕ}

theorem separated_shell (hr : Discount r) (hq : 0 < q) (hc : q ≤ r) (hh : q ≤ 1/2)
    (hp : UnitPt p) (ha : Avoid p k) (n : ℕ) (hx : UnitPt x) (hs : Shell p x n) :
    2*q^4*q^k*r^n ≤ energy r p x ∧ energy r p x ≤ (2/(1-r)/r^k)*r^n := by
  induction n using Nat.strong_induction_on generalizing p x with
  | ind n ih =>
    rcases le_or_gt n k with hn|hn
    · have hg := shell_lower hr hq hc hh hp hx n hs.1
      have hb := (energy_bounds hr p hx).2
      have hrk := pow_le_pow_of_le_one hr.1.le hr.2.le hn
      have hr0 := pow_pos hr.1 k
      have hv := sub_pos.mpr hr.2
      constructor
      · apply le_trans _ hg
        apply le_trans (mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ hr.1.le hr.2.le))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le (hc.trans hr.2.le) hn)
          (by positivity)
      apply hb.trans
      exact (div_mul_cancel₀ (2/(1-r)) hr0.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left hrk (by positivity))
    cases n with
    | zero => omega
    | succ n =>
      have hm := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
        (show k ≤ n+1 by omega)
      have hl : loss p x = 0 := same_branch (by
        have he : (1/2:ℝ)^k ≤ clearance p := ha 0
        linarith [hs.2,abs_nonneg (p-x)])
      have ht : Avoid (fold p) k := by
        intro i
        rw [← advance]
        exact ha _
      obtain ⟨h₁,h₂⟩ := ih n (by omega) (fold_unit hp) ht (fold_unit hx) (shell_step hs hx hl)
      rw [energy_step hr p hx,hl,zero_add,pow_succ r n]
      constructor
      · linarith only [mul_le_mul_of_nonneg_left h₁ hr.1.le]
      linarith only [mul_le_mul_of_nonneg_left h₂ hr.1.le]

theorem separated_both (hb : Envelope b r l u) (hp : UnitPt p) (ha : Separated p) :
    Lower b r p ∧ Upper b r p := by
  obtain ⟨k,hk⟩ := ha
  let q := min r (1/2)
  have hq : 0 < q := lt_min hb.1.1 (by norm_num)
  have hr := hb.1.1
  have hv := sub_pos.mpr hb.1.2
  have hl := hb.2.1
  have hu := hb.2.2.1
  have H (n : ℕ) {x : ℝ} (hx : UnitPt x) (hs : Shell p x n) :=
    separated_shell hb.1 hq (min_le_left _ _) (min_le_right _ _) hp (k := k) hk n hx hs
  constructor
  · refine ⟨l*(2*q^4*q^k),by positivity,?_⟩
    intro n x hx hs
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (H n hx hs).1 hl.le).trans (comparison hb hp hx).1
  refine ⟨u*(2/(1-r)/r^k),by positivity,?_⟩
  intro n x hx hs
  rw [mul_assoc]
  exact (comparison hb hp hx).2.trans (mul_le_mul_of_nonneg_left (H n hx hs).2 hu.le)

theorem lower_slow (hb : Envelope b r l u) (hp : UnitPt p) (hc : r ≤ 1/2) :
    Lower b r p := by
  have hr := hb.1.1
  have hl := hb.2.1
  refine ⟨l*(2*r^4),by positivity,?_⟩
  intro n x hx hs
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (shell_lower hb.1 hr le_rfl hc hp hx n hs.1)
    hl.le).trans (comparison hb hp hx).1

theorem upper_fast (hb : Envelope b r l u) (hp : UnitPt p) (hc : 1/2 ≤ r) :
    Upper b r p := by
  have hv := sub_pos.mpr hb.1.2
  have hu := hb.2.2.1
  refine ⟨u*(1+2/(1-r)),by positivity,?_⟩
  intro n x hx hs
  rw [mul_assoc]
  exact (comparison hb hp hx).2.trans
    (mul_le_mul_of_nonneg_left (shell_upper hb.1 hc hp hx n hs.2) hu.le)

theorem maximizer (hb : Envelope b r l u) (hp : UnitPt p) (hx : UnitPt x)
    (hne : x ≠ p) : score b p x < score b p p := by
  have hg := (mul_pos hb.2.1 (positive_energy hb.1 hp hx hne)).trans_le (comparison hb hp hx).1
  exact sub_pos.mp hg

end Tent
