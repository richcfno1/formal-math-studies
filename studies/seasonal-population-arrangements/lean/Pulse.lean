import Timings
import Mathlib.Tactic.FieldSimp

/-! Explicit periodic response and its Beverton–Holt interpretation. -/

namespace Season
open Finset
noncomputable section

variable {m : ℕ} [NeZero m] {n k a b s : ℕ} {i j : ZMod m}
  {g h : ZMod m → ℕ} {r A t : ℝ}

def Rate (r : ℝ) : Prop := 0 < r ∧ r < 1
def Level (r A : ℝ) : Prop := Rate r ∧ 1/(1-r) < A

def history (r : ℝ) (g : ZMod m → ℕ) (i : ZMod m) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, r ^ lag g i j

def pulse (r : ℝ) (g : ZMod m → ℕ) (i : ZMod m) : ℝ :=
  history r g i m / (1-r^(∑ j, g j))

def Orbit (r : ℝ) (g : ZMod m → ℕ) (z : ZMod m → ℝ) : Prop :=
  ∀ i, z i = 1 + r^(g i) * z (i+1)

def step (R K x : ℝ) : ℝ := R*K*x/(K+(R-1)*x)
def capacity (r A u : ℝ) : ℝ := 1/(A-u/(1-r))
def stock (A z : ℝ) : ℝ := 1/(A-z)

theorem ceiling_pos (hr : Rate r) : 0 < 1/(1-r) :=
  one_div_pos.mpr (sub_pos.mpr hr.2)

theorem base_pos (ha : Level r A) : 0<A := (ceiling_pos ha.1).trans ha.2

theorem denominator (hr : Rate r) (hg : Timing g n) : 0 < 1-r^n :=
  sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 (length_pos hg).ne')

omit [NeZero m] in
theorem history_step (r : ℝ) (g : ZMod m → ℕ) (i : ZMod m) (k : ℕ) :
    history r g i (k+1) = 1+r^(g i) * history r g (i+1) k := by
  rw [history,history,sum_range_succ']
  simp only [lag_succ,lag_zero,pow_add,pow_zero,← mul_sum]
  rw [add_comm]

theorem pulse_formula (hg : Timing g n) (r : ℝ) (i : ZMod m) :
    pulse r g i = history r g i m/(1-r^n) := by rw [pulse,hg.2]

theorem history_wrap (hg : Timing g n) (r : ℝ) (i : ZMod m) :
    history r g i m+r^n = 1+r^(g i)*history r g (i+1) m := by
  rw [← history_step,history,history,sum_range_succ,lag_period hg]

theorem pulse_orbit (hr : Rate r) (hg : Timing g n) : Orbit r g (pulse r g) := by
  intro i
  rw [pulse_formula hg,pulse_formula hg,← mul_div_assoc,
    div_eq_iff (denominator hr hg).ne',add_mul,div_mul_cancel₀ _ (denominator hr hg).ne']
  linarith [history_wrap hg r i]

omit [NeZero m] in
theorem orbit_iter {z : ZMod m → ℝ} (hz : Orbit r g z) (i : ZMod m) (k : ℕ) :
    z i = history r g i k + r^(lag g i k)*z (i+k) := by
  induction k generalizing i with
  | zero => simp [history]
  | succ k ih =>
    rw [history_step,lag_succ,pow_add,Nat.cast_succ,← add_assoc,
      add_right_comm i (k:ZMod m)]
    calc
      z i = 1+r^(g i)*(history r g (i+1) k+r^(lag g (i+1) k)*z (i+1+k)) := by
        rw [← ih,hz i]
      _ = _ := by ring

theorem unique_orbit (hr : Rate r) (hg : Timing g n) {z : ZMod m → ℝ}
    (hz : Orbit r g z) : z = pulse r g := by
  funext i
  have he := orbit_iter hz i m
  rw [lag_period hg,ZMod.natCast_self,add_zero] at he
  rw [pulse_formula hg,eq_div_iff (denominator hr hg).ne']
  linarith

theorem pulse_positive (hr : Rate r) (hg : Timing g n) (i : ZMod m) : 0 ≤ pulse r g i := by
  rw [pulse_formula hg]
  exact div_nonneg (sum_nonneg fun _ _ => (pow_pos hr.1 _).le) (denominator hr hg).le

theorem pulse_bounds (hr : Rate r) (hg : Timing g n) (i : ZMod m) :
    1 ≤ pulse r g i ∧ pulse r g i ≤ 1/(1-r) := by
  have ho := pulse_orbit hr hg
  obtain ⟨j,_,hj⟩ := exists_max_image univ (pulse r g) univ_nonempty
  have hj' := hj (j+1) (mem_univ _)
  have hp : r^(g j) ≤ r := by
    simpa using pow_le_pow_of_le_one hr.1.le hr.2.le (hg.1 j)
  have hh := mul_le_mul hp hj' (pulse_positive hr hg _) hr.1.le
  constructor
  · linarith [ho i,mul_nonneg (pow_pos hr.1 (g i)).le (pulse_positive hr hg (i+1))]
  · refine (hj _ (mem_univ i)).trans ((le_div_iff₀ (sub_pos.mpr hr.2)).mpr ?_)
    linarith [ho j]

theorem input_bounds (ha : Level r A) (hg : Timing g n) (i : ZMod m) (k : ℕ) :
    0 ≤ r^k * pulse r g i ∧ r^k * pulse r g i < A :=
  ⟨mul_nonneg (pow_pos ha.1.1 k).le (pulse_positive ha.1 hg _),
    ((mul_le_of_le_one_left (pulse_positive ha.1 hg i)
      (pow_le_one₀ ha.1.1.le ha.1.2.le)).trans (pulse_bounds ha.1 hg i).2).trans_lt ha.2⟩

theorem stock_pos {z : ℝ} (hz : z<A) : 0<stock A z := one_div_pos.mpr (sub_pos.mpr hz)

theorem capacity_pos (ha : Level r A) {u : ℝ} (hu : u ≤ 1) : 0 < capacity r A u :=
  one_div_pos.mpr (sub_pos.mpr ((div_le_div_of_nonneg_right hu
    (sub_pos.mpr ha.1.2).le).trans_lt ha.2))

theorem to_step (ha : Level r A) {z u : ℝ} (hz : z<A) (hu : u ≤ 1) :
    step (1/r) (capacity r A u) (stock A z) = stock A (r*z+u) := by
  have h₀ := ha.1.1
  have h₁ := sub_pos.mpr ha.1.2
  have h₂ := sub_pos.mpr hz
  have h₃ : 0 < A-u/(1-r) := sub_pos.mpr
    ((div_le_div_of_nonneg_right hu h₁.le).trans_lt ha.2)
  have h₄ : 0 < A-(r*z+u) := by
    have ht := (div_lt_iff₀ h₁).mp ha.2
    nlinarith [mul_lt_mul_of_pos_left hz h₀]
  have hp : 0 < 1/r-1 := sub_pos.mpr ((one_lt_div h₀).mpr ha.1.2)
  have hb := add_pos (capacity_pos ha hu) (mul_pos hp (stock_pos hz))
  rw [step,div_eq_iff hb.ne']
  unfold stock capacity
  have h₅ : 0 < A*(1-r)-u := by linarith [(div_lt_iff₀ h₁).mp (show u/(1-r)<A by linarith)]
  have h₆ : 0 < A - A*r-u := by linarith
  field_simp
  ring

theorem low_update (ha : Level r A) (hg : Timing g n) (i : ZMod m) (k : ℕ) :
    step (1/r) (capacity r A 0) (stock A (r^k * pulse r g i)) =
      stock A (r^(k+1)*pulse r g i) := by
  rw [to_step ha (input_bounds ha hg i k).2 zero_le_one,add_zero,pow_succ',mul_assoc]

theorem high_update (ha : Level r A) (hg : Timing g n) (i : ZMod m) :
    step (1/r) (capacity r A 1) (stock A (r^(g i-1)*pulse r g (i+1))) =
      stock A (pulse r g i) := by
  rw [to_step ha (input_bounds ha hg _ _).2 le_rfl,← mul_assoc,← pow_succ',
    Nat.sub_add_cancel (hg.1 i),add_comm,← pulse_orbit ha.1 hg i]

end
end Season
