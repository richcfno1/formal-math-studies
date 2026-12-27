import Paths
import Mathlib.Data.Finset.Prod

/-! Two and three edges suffice. The bounded formulas use a clipped cost
for zero miss probability, so padding a lottery with null atoms is safe. -/

namespace Trade
open Finset
noncomputable section

variable {m n i j k : ℕ} {p q : ℕ → ℝ} {R : ℝ}

def Two (m : ℕ) (q : ℕ → ℝ) (R : ℝ) : Prop :=
  ∀ i < m, (1-q i)*q (i+1) ≤ R * (1-q i+q (i+1))

def Three (m : ℕ) (q : ℕ → ℝ) (R : ℝ) : Prop :=
  ∀ i j, 0 < i → i < j → j ≤ m →
    1 ≤ step q R 0 i + step q R i j + step q R j (m+1)

theorem step_eq (h : step q R i j < 1) : step q R i j * miss q i j = R := by
  unfold step at h ⊢
  by_cases hm : 0 < miss q i j
  · rw [ite_eq_left hm] at h ⊢
    rw [min_eq_right (le_of_not_ge fun hh => (not_lt.mpr (min_eq_left hh).ge) h),
      div_mul_cancel₀ _ hm.ne']
  rw [ite_eq_right hm] at h
  exact False.elim (lt_irrefl _ h)

theorem two_iff (hq : Grid m q) (hr : 1/4 ≤ R) :
    Two m q R ↔ ∀ i, 0 < i → i ≤ m → 1 ≤ step q R 0 i + step q R i (m+1) := by
  have h (i : ℕ) (hi : i < m) :
      (1-q i)*q (i+1) ≤ R * (1-q i+q (i+1)) ↔
      1 ≤ step q R 0 (i+1) + step q R (i+1) (m+1) := by
    have hx : 0 ≤ 1 - q i := sub_nonneg.mpr (hq.le_one hi.le)
    have hy := hq.nonneg (show i+1 ≤ m by omega)
    have hx' := step_lb hq hr (show 0 < i+1 by omega) (by omega)
    have hy' := step_lb hq hr (show i+1 < m+1 by omega) le_rfl
    have h1 := step_mul hq (by linarith : 0 ≤ R) (show 0 < i+1 by omega) (by omega)
    have h2 := step_mul hq (by linarith : 0 ≤ R) (show i+1 < m+1 by omega) le_rfl
    simp only [miss,Nat.add_sub_cancel,hq.zero,hq.one,add_zero,sub_self,zero_add] at h1 h2
    constructor
    · intro h
      by_contra! hn
      have ha := step_eq (by linarith : step q R 0 (i+1) < 1)
      have hb := step_eq (by linarith : step q R (i+1) (m+1) < 1)
      simp only [miss,Nat.add_sub_cancel,hq.zero,hq.one,add_zero,sub_self,zero_add] at ha hb
      have hp : 0 < (1-q i)*q (i+1) := by
        refine mul_pos (hx.lt_of_ne ?_) (hy.lt_of_ne ?_)
        · intro he
          rw [← he,mul_zero] at ha
          linarith
        intro he
        rw [← he,mul_zero] at hb
        linarith
      linarith only [h,mul_lt_mul_of_pos_right hn hp,
        congrArg (· * q (i+1)) ha,congrArg (· * (1-q i)) hb]
    intro h
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hx hy),
      mul_le_mul_of_nonneg_right h1 hy,mul_le_mul_of_nonneg_right h2 hx]
  constructor
  · intro ht i hi hle
    cases i with
    | zero => omega
    | succ i => exact (h _ hle).mp (ht _ hle)
  exact fun ht i hi => (h i hi).mpr (ht _ (Nat.succ_pos i) hi)

theorem design_iff (hq : Grid m q) :
    Design m q R ↔ 1/4 ≤ R ∧ Two m q R ∧ Three m q R := by
  rw [path_test hq]
  apply and_congr_right
  intro hr
  rw [two_iff hq hr]
  constructor
  · intro h
    refine ⟨fun i hi him => ?_,fun i j hi hij hj => ?_⟩
    · simpa only [zero_add] using h _ ((Walk.nil.snoc hi).snoc (show i < m+1 by omega))
    simpa only [zero_add] using h _
      (((Walk.nil.snoc hi).snoc hij).snoc (show j < m+1 by omega))
  rintro ⟨h2,h3⟩ x w
  cases w with
  | @snoc j _ b w hj =>
    cases w with
    | nil => simp [step,miss,hq.one,hq.zero]
    | @snoc i _ a w hij =>
      cases w with
      | nil =>
        rw [zero_add]
        exact h2 _ hij (by omega)
      | @snoc t _ u w hti =>
        cases w with
        | nil =>
          rw [zero_add]
          exact h3 _ _ hti hij (by omega)
        | @snoc s _ v w hst =>
          linarith only [w.nonneg hq hr (by omega),step_lb hq hr hj le_rfl,
            step_lb hq hr hij (by omega), step_lb hq hr hti (by omega),
            step_lb hq hr hst (by omega)]

theorem step_tangent (hq : Grid m q) (hr : 1/4 ≤ R) (hij : i < j) (hj : j ≤ m+1) :
    2/3 - 4 * miss q i j / 9 ≤ step q R i j := by
  have hm := (hq.bounds hij hj).1
  rw [le_step (by linarith) hm (by linarith)]
  nlinarith only [hr,sq_nonneg (4*miss q i j-3)]

def Light (m : ℕ) (q : ℕ → ℝ) : Prop := ∀ i < m, q (i+1) - q i ≤ 1/8

theorem light_three (hq : Grid m q) (hr : 1/4 ≤ R) (hl : Light m q) :
    Three m q R := by
  intro i j hi hij hj
  have h (t : ℕ) (ht : 0 < t) (hm : t ≤ m) : q t - q (t-1) ≤ 1/8 := by
    simpa only [Nat.sub_add_cancel ht] using hl (t-1) (by omega)
  have ha := step_tangent hq hr hi (by omega)
  have hb := step_tangent hq hr hij (by omega)
  have hc := step_tangent hq hr (show j < m+1 by omega) le_rfl
  simp only [miss,hq.zero,hq.one,Nat.add_sub_cancel] at ha hb hc
  linarith only [ha,hb,hc,h i hi (by omega),h j (by omega) hj]

theorem light_design (hq : Grid m q) (hl : Light m q) (hr : 1/4 ≤ R) :
    Design m q R ↔ Two m q R :=
  (design_iff hq).trans (by rw [and_iff_right hr,and_iff_left (light_three hq hr hl)])
/-- Numerical scores of the short paths, with zero for a vacuous test. -/
def pair (q : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1-q i)*q (i+1)/(1-q i+q (i+1))

def triple (a b c : ℝ) : ℝ := a*b*c / (a*b+a*c+b*c)

def tripleAt (q : ℕ → ℝ) (ij : ℕ × ℕ) :=
  triple (1 - q (ij.1-1)) (miss q ij.1 ij.2) (q ij.2)

theorem pair_le (hq : Grid m q) (hi : i < m) :
    pair q i ≤ R ↔ (1-q i)*q (i+1) ≤ R * (1-q i+q (i+1)) := by
  exact div_le_iff₀ (by linarith [hq.mono (Nat.le_succ i) hi] : 0 < 1-q i + q (i+1))

theorem triple_iff {a b c X Y Z : ℝ} (hr : 0 ≤ R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (h1 : X*a ≤ R) (h2 : Y*b ≤ R) (h3 : Z*c ≤ R)
    (e1 : X < 1 → 0 < a ∧ X*a = R) (e2 : Y < 1 → 0 < b ∧ Y*b = R)
    (e3 : Z < 1 → 0 < c ∧ Z*c = R) :
    triple a b c ≤ R ↔ 1 ≤ X + Y + Z := by
  unfold triple
  constructor
  · intro hh
    by_contra! ht
    obtain ⟨pa,ea⟩ := e1 (by linarith)
    obtain ⟨pb,eb⟩ := e2 (by linarith)
    obtain ⟨pc,ec⟩ := e3 (by linarith)
    rw [div_le_iff₀ (by positivity)] at hh
    linarith only [hh,mul_lt_mul_of_pos_right ht (mul_pos (mul_pos pa pb) pc),
      congrArg (· * (b*c)) ea, congrArg (· * (a*c)) eb, congrArg (· * (a*b)) ec]
  intro hh
  rcases (show 0 ≤ a*b+a*c+b*c by positivity).eq_or_lt with h | h
  · rw [← h,div_zero]; exact hr
  rw [div_le_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg (mul_nonneg ha hb) hc),
    mul_le_mul_of_nonneg_right h1 (mul_nonneg hb hc),
    mul_le_mul_of_nonneg_right h2 (mul_nonneg ha hc),
    mul_le_mul_of_nonneg_right h3 (mul_nonneg ha hb)]

theorem triple_le (hq : Grid m q) (hr : 1/4 ≤ R) (hi : 0 < i) (hij : i < j) (hj : j ≤ m) :
    tripleAt q (i,j) ≤ R ↔ 1 ≤ step q R 0 i + step q R i j + step q R j (m+1) := by
  have h : 0 ≤ R := by linarith
  have h1 : miss q 0 i = 1 - q (i-1) := by simp [miss,hq.zero]
  have h3 : miss q j (m+1) = q j := by simp [miss,hq.one]
  change triple (1-q (i-1)) (miss q i j) (q j) ≤ R ↔ _
  rw [← h1,← h3]
  have hl {u v : ℕ} (hu : u < v) (hv : v ≤ m+1) : 0 ≤ step q R u v :=
    (by norm_num : (0:ℝ) ≤ 1/4).trans (step_lb hq hr hu hv)
  have he {u v : ℕ} (ht : step q R u v < 1) : 0 < miss q u v ∧ step q R u v * miss q u v = R := by
    refine ⟨?_,step_eq ht⟩
    by_contra! hn
    rw [step,ite_eq_right (not_lt.mpr hn)] at ht
    exact lt_irrefl _ ht
  have hj' : j < m+1 := by omega
  exact triple_iff h (hq.bounds hi (by omega)).1 (hq.bounds hij (by omega)).1
    (hq.bounds hj' le_rfl).1 (hl hi (by omega)) (hl hij (by omega)) (hl hj' le_rfl)
    (step_mul hq h hi (by omega)) (step_mul hq h hij (by omega))
    (step_mul hq h hj' le_rfl) he he he

def tests (m : ℕ) (q : ℕ → ℝ) : Finset ℝ := by
  classical
  exact insert (1/4) (((range m).image (pair q)) ∪
    ((((Icc 1 m) ×ˢ (Icc 1 m)).filter fun ij => ij.1 < ij.2).image (tripleAt q)))

theorem tests_nonempty (m : ℕ) (q : ℕ → ℝ) : (tests m q).Nonempty := by
  unfold tests
  exact insert_nonempty _ _

def value (m : ℕ) (q : ℕ → ℝ) := (tests m q).max' (tests_nonempty m q)

theorem value_iff (hq : Grid m q) : value m q ≤ R ↔ Design m q R := by
  classical
  rw [value,max'_le_iff,design_iff hq,tests]
  simp only [forall_mem_insert,forall_mem_union,forall_mem_image,mem_range,mem_filter,
    mem_product,mem_Icc]
  apply and_congr_right
  intro hr
  exact and_congr ⟨fun h i hi => (pair_le hq hi).mp (h hi),
    fun h i hi => (pair_le hq hi).mpr (h i hi)⟩
    ⟨fun h i j hi hij hj => (triple_le hq hr hi hij hj).mp (h (by dsimp; omega)),
    fun h ij hh => (triple_le hq hr hh.1.1.1 hh.2 hh.1.2.2).mpr
      (h _ _ hh.1.1.1 hh.2 hh.1.2.2)⟩

theorem optimum (hq : Grid m q) :
    IsLeast {R | Design m q R} (value m q) ∧
    Grid (m+1) (greatest q (value m q)) ∧ Cap m (greatest q (value m q)) q (value m q) := by
  have he := (value_iff hq).mp le_rfl
  have hk := (path_test hq).mp he
  exact ⟨⟨he,fun _ h => (value_iff hq).mpr h⟩,build hq hk.1 hk.2⟩

end
end Trade
